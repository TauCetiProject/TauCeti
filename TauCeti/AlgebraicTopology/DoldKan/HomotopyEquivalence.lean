/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

/-!
# Naturality of the Dold–Kan homotopy

For a simplicial object `X` in a preadditive category, Mathlib constructs a homotopy
`AlgebraicTopology.DoldKan.homotopyPInftyToId` from the projector `PInfty` on the alternating face
map complex of `X` to the identity. This file shows that the homotopy is natural in `X`, as is the
projector itself (`AlgebraicTopology.DoldKan.PInfty_f_naturality`), and computes the projector in
degree `1`.

## Main results

* `AlgebraicTopology.DoldKan.homotopyPInftyToId_hom_naturality`: the components of the homotopy
  from `PInfty` to the identity are natural.
* `AlgebraicTopology.DoldKan.PInfty_f_one`: in degree `1`, `PInfty` is `1 - σ₀ ∘ δ₁`.
-/

public section

open CategoryTheory CategoryTheory.SimplicialObject Opposite
open scoped Simplicial DoldKan

namespace AlgebraicTopology.DoldKan

variable {C : Type*} [Category* C] [Preadditive C] {X Y : SimplicialObject C}

/-- The components of the null-homotopies of the maps `Hσ q` are natural. -/
@[reassoc]
theorem homotopyHσToZero_hom_naturality (q i j : ℕ) (f : X ⟶ Y) :
    f.app (op ⦋i⦌) ≫ (homotopyHσToZero q : Homotopy (Hσ q : K[Y] ⟶ K[Y]) 0).hom i j =
      (homotopyHσToZero q : Homotopy (Hσ q : K[X] ⟶ K[X]) 0).hom i j ≫ f.app (op ⦋j⦌) := by
  simp only [homotopyHσToZero, Homotopy.nullHomotopy'_hom]
  split_ifs with h
  · exact hσ'_naturality q i j h f
  · exact Limits.comp_zero.trans Limits.zero_comp.symm

variable (X) in
/-- The components of the inductive homotopy from `P (q + 1)` to the identity. -/
theorem homotopyPToId_succ_hom (q i j : ℕ) :
    (homotopyPToId X (q + 1)).hom i j =
      (homotopyPToId X q).hom i j + (P q).f i ≫ (homotopyHσToZero q).hom i j := by
  simp only [homotopyPToId, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.add_hom,
    Homotopy.compLeft_hom, Pi.zero_apply, zero_add, add_zero]

/-- The homotopies from the projectors `P q` to the identity are natural. -/
@[reassoc (attr := simp)]
theorem homotopyPToId_hom_naturality (q i j : ℕ) (f : X ⟶ Y) :
    f.app (op ⦋i⦌) ≫ (homotopyPToId Y q).hom i j =
      (homotopyPToId X q).hom i j ≫ f.app (op ⦋j⦌) := by
  induction q with
  | zero => exact Limits.comp_zero.trans Limits.zero_comp.symm
  | succ q ih =>
    rw [homotopyPToId_succ_hom, homotopyPToId_succ_hom, Preadditive.comp_add]
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm
    refine congrArg₂ (· + ·) ih ?_
    refine (P_f_naturality_assoc q i f _).trans ?_
    exact (congrArg ((P q).f i ≫ ·) (homotopyHσToZero_hom_naturality q i j f)).trans
      (Category.assoc _ _ _).symm

/-- The homotopy from the projector `PInfty` to the identity is natural. -/
-- Not `@[simp]`: Mathlib's simp lemma `homotopyPInftyToId_hom` rewrites the components to those of
-- `homotopyPToId`, for which `homotopyPToId_hom_naturality` is the simp lemma.
@[reassoc]
theorem homotopyPInftyToId_hom_naturality (i j : ℕ) (f : X ⟶ Y) :
    f.app (op ⦋i⦌) ≫ (homotopyPInftyToId Y).hom i j =
      (homotopyPInftyToId X).hom i j ≫ f.app (op ⦋j⦌) :=
  homotopyPToId_hom_naturality (j + 1) i j f

variable (X) in
/-- In degree `1`, the projector `PInfty` is `1 - σ₀ ∘ δ₁`. -/
theorem PInfty_f_one : (PInfty.f 1 : X _⦋1⦌ ⟶ X _⦋1⦌) = 𝟙 _ - X.δ 1 ≫ X.σ 0 := by
  have h := HigherFacesVanish.comp_Hσ_eq (X := X) (φ := 𝟙 (X _⦋1⦌)) (n := 0) (a := 0) (q := 0)
    (fun j hj ↦ absurd hj (by omega)) rfl
  rw [Category.id_comp, Category.id_comp] at h
  rw [PInfty_f, P_succ, P_zero, Category.id_comp, HomologicalComplex.add_f_apply, h,
    sub_eq_add_neg]
  -- The indices in `h` are the numerals `1` and `0` written as explicit elements of `Fin`.
  rfl

end AlgebraicTopology.DoldKan
