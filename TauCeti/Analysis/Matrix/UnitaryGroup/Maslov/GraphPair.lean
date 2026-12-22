/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Crossing
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Pair

/-!
# The Maslov index of a pair of paths of Lagrangian graphs

For real symmetric matrices `A` and `B`, the graphs `{x + i A x}` and `{x + i B x}` are Lagrangian
subspaces of `ℂⁿ`, and they meet in the image of the kernel of `A - B`
(`Matrix.realImage_one_add_I_smul_inf_realImage_one_add_I_smul`, in
`TauCeti.LinearAlgebra.TotallyReal.Euclidean`). This file computes the Maslov
index `Matrix.UnitaryGroup.pairMaslovIndex` of a pair of paths of such graphs.

**Localization** (`Matrix.UnitaryGroup.pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley`).
If `t ↦ A t` and `t ↦ B t` are continuous paths of real symmetric matrices, and `γ` and `δ` paths
of unitary frames of their graphs, then the pair index is half the change of the signature of the
difference:

`μ(Gr A, Gr B) = (sign (A 1 - B 1) - sign (A 0 - B 0)) / 2`.

This is the localization axiom of Robbin and Salamon for pairs. The proof deforms the pair
`(Gr A, Gr B)` through the pairs `(Gr (A - s B), Gr ((1 - s) B))`, `0 ≤ s ≤ 1`, to the pair
`(Gr (A - B), ℝⁿ)`, whose index is given by the localization axiom
`Matrix.UnitaryGroup.maslovIndex_eq_signature_sub_of_souriau_eq_cayley` relative to `ℝⁿ`. Along
the deformation the two graphs still meet in the image of the kernel of `A - B`, so the
intersections at the endpoints keep their dimension and the homotopy axiom
`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_homotopy_of_finrank_eq` applies. The frames of the
deformation come from `Matrix.UnitaryGroup.exists_continuousMap_realImage_eq_and_souriau_eq_cayley`
over the unit square.

**Crossing forms**
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley`). The
crossings of the pair are the parameters at which the two graphs meet, that is, at which `A t - B t`
is singular. If at each of them `A - B` has a derivative `C' t` and the crossing form
`Matrix.crossingForm (A t - B t) (C' t)` is nondegenerate, the pair index is the sum of the
signatures of the crossing forms, the crossings at the endpoints counting one half. When `A` and `B`
have derivatives `A' t` and `B' t`, so that `C' t = A' t - B' t`, this crossing form is, in the
frames `x ↦ x + i A x` and `x ↦ x + i B x` with velocities `x ↦ i A' x` and `x ↦ i B' x`, the
difference `Γ(Λ, t) - Γ(Λ', t)` of the crossing forms `ω (Z x, Z' x)` of the two paths on their
intersection: the crossing form of a pair of Robbin and Salamon
(`Matrix.crossingForm_sub_sub_apply`).

## Main results

* `Matrix.crossingForm_sub_sub_apply`: the crossing form of `A - B` and `A' - B'` is the difference
  of the crossing forms of the two paths of graphs in their frames.
* `Matrix.UnitaryGroup.pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley`: the localization
  axiom for pairs of paths of graphs.
* `Matrix.UnitaryGroup.pairMaslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley`: the
  crossing form formula for pairs of paths of graphs with regular crossings.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Section 3 (the Maslov index of a pair of Lagrangian paths, its localization axiom and the
  crossing form of a pair).
-/

public section

open Module Set TauCeti
open scoped unitInterval

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The crossing form of a pair of graphs -/

/-- **The crossing form of a pair of graphs, in frames.** Frame the graphs `{x + i A x}` and
`{x + i B x}` by `x ↦ x + i A x` and `x ↦ x + i B x`, with velocities `x ↦ i A' x` and
`x ↦ i B' x`. At a vector `x` of the kernel of `A - B`, where the two frames meet, the crossing
form of `A - B` and `A' - B'` is the difference of the crossing forms `Im ⟪Z x, Z' x⟫` of the two
paths: the crossing form `Γ(Λ, t) - Γ(Λ', t)` of the pair of Robbin and Salamon. -/
theorem crossingForm_sub_sub_apply (A A' B B' : Matrix n n ℝ)
    (x : LinearMap.ker (A - B).mulVecLin) :
    crossingForm (A - B) (A' - B') x =
      (inner ℂ (complexFrame 1 A x) (complexFrame 0 A' x)).im -
        (inner ℂ (complexFrame 1 B x) (complexFrame 0 B' x)).im := by
  simp [im_inner_complexFrame, sub_mulVec, dotProduct_sub]

namespace UnitaryGroup

/-! ### The localization axiom for pairs -/

/-- **The localization axiom for pairs of paths of graphs.** Let `t ↦ A t` and `t ↦ B t` be
continuous paths of real symmetric matrices, and `γ` and `δ` paths of unitary frames of their
graphs `{x + i A t x}` and `{x + i B t x}`, that is, with Souriau maps the Cayley transforms of
`A t` and `B t`. Then the Maslov index of the pair is half the change of the signature of
`A - B`. -/
theorem pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley {U V U' V' : unitaryGroup n ℂ}
    (γ : Path U V) (δ : Path U' V') {A B : I → Matrix n n ℝ} (hAc : Continuous A)
    (hBc : Continuous B) (hA : ∀ t, (A t).IsHermitian) (hB : ∀ t, (B t).IsHermitian)
    (hγ : ∀ t, (souriau (γ t) : Matrix n n ℂ) = cayley ((A t).map ((↑) : ℝ → ℂ)))
    (hδ : ∀ t, (souriau (δ t) : Matrix n n ℂ) = cayley ((B t).map ((↑) : ℝ → ℂ))) :
    pairMaslovIndex γ δ = (signature (A 1 - B 1) - signature (A 0 - B 0) : ℝ) / 2 := by
  -- Deform `(Gr A, Gr B)` through `(Gr (A - s B), Gr ((1 - s) B))` to `(Gr (A - B), ℝⁿ)`.
  let a : I × I → Matrix n n ℝ := fun p ↦ A p.2 - (p.1 : ℝ) • B p.2
  let b : I × I → Matrix n n ℝ := fun p ↦ (1 - (p.1 : ℝ)) • B p.2
  have hab (p : I × I) : a p - b p = A p.2 - B p.2 := by
    simp only [a, b, sub_smul, one_smul]
    abel
  obtain ⟨F, hF⟩ := exists_continuousMap_realImage_eq_and_souriau_eq_cayley
    (A := a) (by fun_prop) fun p ↦ (hA p.2).sub ((hB p.2).smul (IsSelfAdjoint.all _))
  obtain ⟨G, hG⟩ := exists_continuousMap_realImage_eq_and_souriau_eq_cayley
    (A := b) (by fun_prop) fun p ↦ (hB p.2).smul (IsSelfAdjoint.all _)
  let γ₀ : Path (F (0, 0)) (F (0, 1)) := ⟨⟨fun t ↦ F (0, t), by fun_prop⟩, rfl, rfl⟩
  let γ₁ : Path (F (1, 0)) (F (1, 1)) := ⟨⟨fun t ↦ F (1, t), by fun_prop⟩, rfl, rfl⟩
  let δ₀ : Path (G (0, 0)) (G (0, 1)) := ⟨⟨fun t ↦ G (0, t), by fun_prop⟩, rfl, rfl⟩
  let δ₁ : Path (G (1, 0)) (G (1, 1)) := ⟨⟨fun t ↦ G (1, t), by fun_prop⟩, rfl, rfl⟩
  -- Along the deformation the graphs meet in a subspace of the dimension of `ker (A - B)`.
  have hk (x : I) (s : I) :
      finrank ℝ ((F (s, x) : Matrix n n ℂ).realImage ⊓ (G (s, x) : Matrix n n ℂ).realImage :
        Submodule ℝ (EuclideanSpace ℂ n)) = finrank ℝ (LinearMap.ker (A x - B x).mulVecLin) := by
    rw [(hF _).1, (hG _).1, finrank_realImage_one_add_I_smul_inf_realImage_one_add_I_smul, hab]
  -- At `s = 0` the deformation frames `(Gr A, Gr B)`.
  have h₀ : pairMaslovIndex γ δ = pairMaslovIndex γ₀ δ₀ :=
    pairMaslovIndex_eq_of_souriau_eq
      (fun t ↦ Subtype.ext <| (hγ t).trans <| ((hF (0, t)).2.trans (by simp [a])).symm)
      (fun t ↦ Subtype.ext <| (hδ t).trans <| ((hG (0, t)).2.trans (by simp [b])).symm)
  -- At `s = 1` the second path frames the constant `ℝⁿ`, the graph of `0`.
  have h₁ : pairMaslovIndex γ₁ δ₁ = maslovIndex γ₁ :=
    (pairMaslovIndex_eq_of_souriau_eq (fun _ ↦ rfl)
      (fun t ↦ Subtype.ext <| ((hG (1, t)).2.trans
        (by simp [b, cayley_zero] : _ = (1 : Matrix n n ℂ))).trans (by simp))).trans
      (pairMaslovIndex_refl_one γ₁)
  rw [h₀, pairMaslovIndex_eq_of_homotopy_of_finrank_eq γ₀ γ₁ δ₀ δ₁ F G (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (hk 0) (hk 1), h₁,
    maslovIndex_eq_signature_sub_of_souriau_eq_cayley γ₁ (A := fun t ↦ A t - B t) (by fun_prop)
      (fun t ↦ (hA t).sub (hB t)) fun t ↦ (hF (1, t)).2.trans (by simp [a])]

/-! ### Crossing forms -/

/-- **The crossing form formula for pairs of paths of graphs.** Let `t ↦ A t` and `t ↦ B t` be
paths of real symmetric matrices, continuous on `[0, 1]`, and `γ` and `δ` paths of unitary frames
of their graphs `{x + i A t x}` and `{x + i B t x}`. The crossings of the pair are the parameters
`t ∈ [0, 1]` at which the two graphs meet, where `A t - B t` is singular. Suppose that at each of
them `A - B` has entrywise derivative `C' t` within `[0, 1]` and the crossing form
`Matrix.crossingForm (A t - B t) (C' t)` is nondegenerate. Then the Maslov index of the pair is the
sum of the signatures of the crossing forms, the crossings at the endpoints counting one half.
For differentiable `A` and `B`, `C' t = A' t - B' t` and the crossing form is the difference of the
crossing forms of the two paths (`Matrix.crossingForm_sub_sub_apply`). -/
theorem pairMaslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley
    {U V U' V' : unitaryGroup n ℂ} (γ : Path U V) (δ : Path U' V') {A B C' : ℝ → Matrix n n ℝ}
    (hAc : ContinuousOn A (Icc 0 1)) (hBc : ContinuousOn B (Icc 0 1))
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, (A t).IsHermitian) (hB : ∀ t ∈ Icc (0 : ℝ) 1, (B t).IsHermitian)
    (hγ : ∀ t : I, (souriau (γ t) : Matrix n n ℂ) = cayley ((A t).map ((↑) : ℝ → ℂ)))
    (hδ : ∀ t : I, (souriau (δ t) : Matrix n n ℂ) = cayley ((B t).map ((↑) : ℝ → ℂ)))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (A t - B t).det = 0 →
      ∀ i j, HasDerivWithinAt (fun r ↦ (A r - B r) i j) (C' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (A t - B t).det = 0 →
      (crossingForm (A t - B t) (C' t)).Nondegenerate) :
    pairMaslovIndex γ δ =
      (((sigPos (crossingForm (A 0 - B 0) (C' 0)) : ℤ) - sigNeg (crossingForm (A 0 - B 0) (C' 0)) +
        ((sigPos (crossingForm (A 1 - B 1) (C' 1)) : ℤ) -
          sigNeg (crossingForm (A 1 - B 1) (C' 1))) : ℤ) : ℝ) / 2 +
      ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
        ((sigPos (crossingForm (A t - B t) (C' t)) : ℤ) -
          sigNeg (crossingForm (A t - B t) (C' t))) : ℤ) : ℝ) := by
  -- The localization axiom: the index is half the change of the signature of `A - B`.
  have hloc := pairMaslovIndex_eq_signature_sub_of_souriau_eq_cayley γ δ
    (A := fun t : I ↦ A t) (B := fun t : I ↦ B t)
    (hAc.comp_continuous continuous_subtypeVal fun t ↦ t.property)
    (hBc.comp_continuous continuous_subtypeVal fun t ↦ t.property) (fun t ↦ hA t t.property)
    (fun t ↦ hB t t.property) hγ hδ
  simp only [Icc.coe_one, Icc.coe_zero] at hloc
  rw [hloc, ← Int.cast_sub, signature_sub_signature_eq_crossingForm_add_two_mul_finsum
    (A := fun t ↦ A t - B t) zero_lt_one (hAc.sub hBc)
    (fun t ht ↦ ((hA t ht).sub (hB t ht)).isSymm) hd hreg]
  push_cast
  ring

end UnitaryGroup

end Matrix
