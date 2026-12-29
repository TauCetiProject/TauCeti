/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.Algebra.Lie.Presentation.Serre.Signed.Action
public import TauCeti.Algebra.Module.GradedModule.SignTwist
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.Presentation.Serre.Noetherian

/-!
# Removing the signs from an action of the Chevalley generators

Let `V` be a torsion-free Noetherian module over a domain of characteristic zero, for instance a
finite-dimensional vector space or a finite free `ℤ`-module. Let `V` be graded by an abelian group
`Q`, with operators `Eᵢ` and `Fᵢ` that satisfy the relations between the Chevalley generators `eᵢ`
and `fⱼ` up to signs `σᵢ` (`TauCeti.IsSignedChevalleyAction`), for degrees `αᵢ` and additive maps
`pᵢ : Q → ℤ`. Let `pᵢ(αⱼ) = Cᵢⱼ` for an integer matrix `C` with diagonal entries `2`.

Change the signs of `Eᵢ` and `Fᵢ` on each graded piece. If this cancels the signs `σᵢ` and the new
`Eᵢ` and `Fⱼ` commute for `i ≠ j`, the new operators form a Serre system for `C` together with their
commutators `Hᵢ`. The higher Serre relations need not be assumed: they hold because the Lie algebra
of all operators on `V` is torsion-free and Noetherian (`TauCeti.IsSerreSystem.of_isNoetherian`).

## Main results

* `TauCeti.IsSignedChevalleyAction.exists_isSerreSystem`: the Serre system. The operator `Hᵢ` is
  multiplication by `pᵢ(μ)` in degree `μ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33, for the quasi-classical case, in which every `vᵢ` is `±1`.
-/

public section

open _root_.Module

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K Q V : Type*} [CommRing K] [IsDomain K] [CharZero K] [AddCommGroup Q]
  [DecidableEq Q] [AddCommGroup V] [Module K V] [Module.IsTorsionFree K V] [IsNoetherian K V]
  {C : Matrix ι ι ℤ} {α : ι → Q} {p : ι → Q →+ ℤ} {σ : ι → ℤˣ} {G : InternalGrading K V Q}
  {E F : ι → End K V}

/-- **Removing the signs.** Let `Eᵢ` and `Fᵢ` satisfy the relations between the Chevalley generators
up to the signs `σᵢ` on a torsion-free Noetherian graded module over a domain of characteristic
zero, with `pᵢ(αⱼ) = Cᵢⱼ` and `Cᵢᵢ = 2`. Let `eᵢ` and `hᵢ` be sign-valued functions of the degree
with `hⱼ(μ) eᵢ(μ - αⱼ) = eᵢ(μ) hⱼ(μ + αᵢ)` for `i ≠ j` and `hᵢ(μ) eᵢ(μ - αᵢ) = σᵢ^(pᵢ(μ) - 1)`. Then
the operators `eᵢ(μ) Eᵢ` and `hᵢ(μ) Fᵢ`, on the piece of degree `μ`, are part of a Serre system for
`C` in which `Hᵢ` is multiplication by `pᵢ(μ)` on the piece of degree `μ`. If the `αᵢ` are linearly
independent and the signs satisfy `σᵢ^(Cᵢⱼ) = σⱼ^(Cⱼᵢ)` for all `i` and `j`, such functions are
given by `LinearIndependent.exists_signs_mul_eq_zpow`. -/
theorem IsSignedChevalleyAction.exists_isSerreSystem (hEF : IsSignedChevalleyAction α p σ G E F)
    (hC : ∀ i, C i i = 2) (hp : ∀ i j, p i (α j) = C i j) {e h : ι → Q → ℤˣ}
    (hne : ∀ i j μ, i ≠ j → h j μ * e i (μ - α j) = e i μ * h j (μ + α i))
    (hhe : ∀ i μ, h i μ * e i (μ - α i) = σ i ^ (p i μ - 1)) :
    ∃ H : ι → End K V, IsSerreSystem K C H (fun i => G.signTwist (e i) (E i))
      (fun i => G.signTwist (h i) (F i)) ∧ ∀ i μ, ∀ x ∈ G.piece μ, H i x = p i μ • x := by
  have heh (i : ι) (μ : Q) : e i μ * h i (μ + α i) = σ i ^ (p i μ - 1) := by
    have h₀ := hhe i (μ + α i)
    rw [add_sub_cancel_right, map_add, hp, hC, add_sub_right_comm, zpow_add, zpow_ofNat,
      Int.units_sq, mul_one] at h₀
    rw [mul_comm, h₀]
  have hE (i μ x) (hx : x ∈ G.piece μ) : E i x ∈ G.piece (μ + α i) :=
    (hEF.isHomogeneous_e i).map_mem hx
  have hF (i μ x) (hx : x ∈ G.piece μ) : F i x ∈ G.piece (μ - α i) := by
    simpa [sub_eq_add_neg] using (hEF.isHomogeneous_f i).map_mem hx
  have h₁ (i j μ x) (hx : x ∈ G.piece μ) : G.signTwist (e i) (E i) (G.signTwist (h j) (F j) x) =
      (h j μ * e i (μ - α j)) • E i (F j x) := by
    rw [G.signTwist_apply_of_mem _ _ hx, LinearMap.map_smul_of_tower,
      G.signTwist_apply_of_mem _ _ (hF j μ x hx), smul_smul]
  have h₂ (i j μ x) (hx : x ∈ G.piece μ) : G.signTwist (h j) (F j) (G.signTwist (e i) (E i) x) =
      (e i μ * h j (μ + α i)) • F j (E i x) := by
    rw [G.signTwist_apply_of_mem _ _ hx, LinearMap.map_smul_of_tower,
      G.signTwist_apply_of_mem _ _ (hE i μ x hx), smul_smul]
  -- The commutators act by the scalars `pᵢ(μ)`.
  have hH (i μ x) (hx : x ∈ G.piece μ) :
      ⁅G.signTwist (e i) (E i), G.signTwist (h i) (F i)⁆ x = p i μ • x := by
    rw [End.commutator_apply, h₁ i i μ x hx, h₂ i i μ x hx, hhe, heh, ← smul_sub, hEF.e_f_self hx,
      smul_smul, Int.units_mul_self, one_smul]
  refine ⟨fun i => ⁅G.signTwist (e i) (E i), G.signTwist (h i) (F i)⁆, .of_isNoetherian hC
    (fun _ => rfl) (fun i j hij => G.linearMap_ext fun μ x hx => ?_)
    (fun i j => G.linearMap_ext fun μ x hx => ?_)
    (fun i j => G.linearMap_ext fun μ x hx => ?_), hH⟩
  · rw [End.commutator_apply, h₁ i j μ x hx, h₂ i j μ x hx, hne i j μ hij, hEF.e_f_of_ne hij,
      sub_self, LinearMap.zero_apply]
  · have hx' := ((hEF.isHomogeneous_e j).signTwist (e j)).map_mem hx
    rw [End.commutator_apply, hH i _ _ hx', hH i μ x hx]
    simp [hp, add_smul]
  · have hx' := ((hEF.isHomogeneous_f j).signTwist (h j)).map_mem hx
    rw [End.commutator_apply, hH i _ _ hx', hH i μ x hx]
    simp [hp, add_smul]

end TauCeti
