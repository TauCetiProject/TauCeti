/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
public import TauCeti.Analysis.Matrix.SymplecticGroup.UnitaryFrame
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Pair

/-!
# Symplectic naturality of the Maslov index of a pair of Lagrangian paths

The Maslov index of a pair of paths of Lagrangians `Λ t = γ t ℝⁿ` and `Λ' t = δ t ℝⁿ` of `ℂⁿ`
(`Matrix.UnitaryGroup.pairMaslovIndex`) is defined through unitary frames, and it is invariant
under moving both paths by a path of unitary matrices
(`Matrix.UnitaryGroup.pairMaslovIndex_mul_mul`). Robbin and Salamon's naturality axiom is
invariance under the larger group of real symplectic matrices, which is the group of changes of
symplectic trivialization. This file proves it: moving both paths by a path `Ψ` of symplectic
matrices does not change the pair index,
`μ(Ψ Λ, Ψ Λ') = μ(Λ, Λ')` (`Matrix.UnitaryGroup.pairMaslovIndex_imageUnitaryFrame`).

Moving a Lagrangian by a symplectic matrix `Ψ`, acting on `ℂⁿ` in the real coordinates
`(Re z, Im z)` (`Matrix.realCoordLin`), gives a Lagrangian with the unitary frame
`TauCeti.GLSymplectic.imageUnitaryFrame Ψ U`, continuous in `Ψ` and `U`.

The proof of naturality joins the identity to `Ψ` inside the symplectic group, which is path
connected, and moves the two paths of Lagrangians along the way. Each symplectic matrix is a
linear isomorphism, so at the two ends of the paths the intersections keep their dimension, and the
homotopy axiom with moving endpoints
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_homotopy_of_finrank_eq`) applies. The general form
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin`) accepts any unitary
frames of the moved Lagrangians.

## Main declarations

* `Matrix.UnitaryGroup.pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin`,
  `Matrix.UnitaryGroup.pairMaslovIndex_imageUnitaryFrame`: the naturality axiom.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 3.2 (the naturality axiom for pairs of Lagrangian paths).
-/

public section

open Module TauCeti
open scoped unitInterval Matrix

namespace Matrix.UnitaryGroup

open TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Symplectic naturality of the pair index.** Let `Ψ` be a path of symplectic matrices, and
let `γ'` and `δ'` be paths of unitary frames of the images `Ψ t (γ t ℝⁿ)` and `Ψ t (δ t ℝⁿ)` of
the paths of Lagrangians framed by `γ` and `δ`. Then the pairs `(γ', δ')` and `(γ, δ)` have the
same pair index: `μ(Ψ Λ, Ψ Λ') = μ(Λ, Λ')`. -/
theorem pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin {A B : GLSymplectic n ℝ}
    (Ψ : Path A B) {U V U' V' X Y X' Y' : unitaryGroup n ℂ} (γ : Path U V) (δ : Path U' V')
    (γ' : Path X Y) (δ' : Path X' Y')
    (hγ : ∀ t, (γ' t : Matrix n n ℂ).realImage = (γ t : Matrix n n ℂ).realImage.map
      (realCoordLin ((Ψ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)))
    (hδ : ∀ t, (δ' t : Matrix n n ℂ).realImage = (δ t : Matrix n n ℂ).realImage.map
      (realCoordLin ((Ψ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :
    pairMaslovIndex γ' δ' = pairMaslovIndex γ δ := by
  -- Join the identity to `Ψ` through the symplectic matrices `g (s, t) = c s A⁻¹ Ψ (s t)`, where
  -- `c` joins `1` to `A`, and move the two paths of Lagrangians along it. At the ends `t = 0`
  -- and `t = 1` the pairs move by a symplectic matrix, so their intersections keep their
  -- dimension.
  let c := PathConnectedSpace.somePath (1 : GLSymplectic n ℝ) A
  let g : C(I × I, GLSymplectic n ℝ) := ⟨fun p ↦ c p.1 * A⁻¹ * Ψ (p.1 * p.2), by fun_prop⟩
  let F : C(I × I, unitaryGroup n ℂ) :=
    ⟨fun p ↦ imageUnitaryFrame (g p) (γ p.2),
      continuous_imageUnitaryFrame.comp (f := fun p : I × I ↦ (g p, γ p.2)) (by fun_prop)⟩
  let G : C(I × I, unitaryGroup n ℂ) :=
    ⟨fun p ↦ imageUnitaryFrame (g p) (δ p.2),
      continuous_imageUnitaryFrame.comp (f := fun p : I × I ↦ (g p, δ p.2)) (by fun_prop)⟩
  let F₀ : Path (F (0, 0)) (F (0, 1)) := ⟨⟨fun t ↦ F (0, t), by fun_prop⟩, rfl, rfl⟩
  let F₁ : Path (F (1, 0)) (F (1, 1)) := ⟨⟨fun t ↦ F (1, t), by fun_prop⟩, rfl, rfl⟩
  let G₀ : Path (G (0, 0)) (G (0, 1)) := ⟨⟨fun t ↦ G (0, t), by fun_prop⟩, rfl, rfl⟩
  let G₁ : Path (G (1, 0)) (G (1, 1)) := ⟨⟨fun t ↦ G (1, t), by fun_prop⟩, rfl, rfl⟩
  have hg₀ (t : I) : g (0, t) = 1 := by simp [g, c]
  have hg₁ (t : I) : g (1, t) = Ψ t := by simp [g, c]
  have hk (x : I) (s : I) : finrank ℝ ((F (s, x) : Matrix n n ℂ).realImage ⊓
      (G (s, x) : Matrix n n ℂ).realImage : Submodule ℝ (EuclideanSpace ℂ n)) =
      finrank ℝ ((γ x : Matrix n n ℂ).realImage ⊓ (δ x : Matrix n n ℂ).realImage :
        Submodule ℝ (EuclideanSpace ℂ n)) :=
    finrank_realImage_imageUnitaryFrame_inf _ _ _
  calc pairMaslovIndex γ' δ' = pairMaslovIndex F₁ G₁ :=
        pairMaslovIndex_eq_of_souriau_eq
          (fun t ↦ souriau_eq_of_realImage_eq (by
            simp [F₁, F, hg₁, realImage_imageUnitaryFrame, hγ]))
          (fun t ↦ souriau_eq_of_realImage_eq (by
            simp [G₁, G, hg₁, realImage_imageUnitaryFrame, hδ]))
    _ = pairMaslovIndex F₀ G₀ :=
        (pairMaslovIndex_eq_of_homotopy_of_finrank_eq F₀ F₁ G₀ G₁ F G (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (hk 0) (hk 1)).symm
    _ = pairMaslovIndex γ δ :=
        pairMaslovIndex_eq_of_souriau_eq (fun t ↦ by simp [F₀, F, hg₀])
          (fun t ↦ by simp [G₀, G, hg₀])

/-- **Symplectic naturality of the pair index.** Moving both paths of Lagrangians by the same path
`Ψ` of symplectic matrices, through the unitary frames
`TauCeti.GLSymplectic.imageUnitaryFrame`, does not change the pair index. -/
@[simp]
theorem pairMaslovIndex_imageUnitaryFrame {A B : GLSymplectic n ℝ} (Ψ : Path A B)
    {U V U' V' : unitaryGroup n ℂ} (γ : Path U V) (δ : Path U' V') :
    pairMaslovIndex ((Ψ.prod γ).map continuous_imageUnitaryFrame)
        ((Ψ.prod δ).map continuous_imageUnitaryFrame) =
      pairMaslovIndex γ δ :=
  pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin Ψ γ δ _ _
    (fun _ ↦ realImage_imageUnitaryFrame _ _) (fun _ ↦ realImage_imageUnitaryFrame _ _)

end Matrix.UnitaryGroup
