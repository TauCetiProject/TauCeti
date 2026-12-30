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

Let `V` be a module over a commutative ring, graded by an abelian group `Q`, with operators `Eᵢ` and
`Fᵢ` that satisfy the relations between the Chevalley generators `eᵢ` and `fⱼ` up to signs `σᵢ`
(`TauCeti.IsSignedChevalleyAction`), for degrees `αᵢ` and additive maps `pᵢ : Q → ℤ`. Let
`pᵢ(αⱼ) = Cᵢⱼ` for an integer matrix `C` with diagonal entries `2`.

Change the signs of `Eᵢ` and `Fᵢ` on each graded piece. If this cancels the signs `σᵢ` and the new
`Eᵢ` and `Fⱼ` commute for `i ≠ j`, then the commutator `Hᵢ` of the new `Eᵢ` and `Fᵢ` is
multiplication by `pᵢ(μ)` in degree `μ`, and all relations of a Serre system for `C` hold except
possibly the higher Serre relations. This needs no assumption on the ring or on `V`.

If `V` is a torsion-free Noetherian module over a domain of characteristic zero, for instance a
finite-dimensional vector space or a finite free `ℤ`-module, then the higher Serre relations hold
too, because the Lie algebra of all operators on `V` is torsion-free and Noetherian
(`TauCeti.IsSerreSystem.of_isNoetherian`).

## Main results

* `TauCeti.IsSignedChevalleyAction.lie_signTwist_self_apply`,
  `TauCeti.IsSignedChevalleyAction.lie_signTwist_of_ne`: the commutators of the new `Eᵢ` and `Fⱼ`.
* `TauCeti.IsSignedChevalleyAction.isSerreSystem_signTwist`: the Serre system, if the higher Serre
  relations are known.
* `TauCeti.IsSignedChevalleyAction.exists_isSerreSystem`: the Serre system on a torsion-free
  Noetherian module over a domain of characteristic zero.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33, for the quasi-classical case, in which every `vᵢ` is `±1`.
-/

public section

open _root_.Module

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K Q V : Type*} [CommRing K] [AddCommGroup Q] [DecidableEq Q] [AddCommGroup V]
  [Module K V] {G : InternalGrading K V Q}

/-- If `H` is multiplication by `p(μ)` on the piece of degree `μ`, for an additive map `p` to `ℤ`,
and `T` is homogeneous of degree `ν`, then `[H, T] = p(ν) T`. -/
theorem _root_.LinearMap.IsHomogeneous.lie_eq_zsmul {p : Q →+ ℤ} {H T : End K V} {ν : Q}
    (hT : LinearMap.IsHomogeneous T G.piece G.piece ν)
    (hH : ∀ μ, ∀ x ∈ G.piece μ, H x = p μ • x) : ⁅H, T⁆ = p ν • T :=
  G.linearMap_ext fun μ x hx => by
    rw [End.commutator_apply, hH _ _ (hT.map_mem hx), hH μ x hx, map_zsmul, ← sub_smul, map_add,
      add_sub_cancel_left, LinearMap.smul_apply]

namespace IsSignedChevalleyAction

variable {C : Matrix ι ι ℤ} {α : ι → Q} {p : ι → Q →+ ℤ} {σ : ι → ℤˣ} {E F : ι → End K V}
  {e h : ι → Q → ℤˣ}

/-- The commutator of `Eᵢ` and `Fⱼ` with signs `eᵢ` and `hⱼ`, on a vector of degree `μ` for which
`Eᵢ Fⱼ` and `Fⱼ Eᵢ` get the same sign, is this sign times the commutator of `Eᵢ` and `Fⱼ`. -/
theorem lie_signTwist_apply_of_mem (hEF : IsSignedChevalleyAction α p σ G E F) {i j : ι} {μ : Q}
    (hs : h j μ * e i (μ - α j) = e i μ * h j (μ + α i)) {x : V} (hx : x ∈ G.piece μ) :
    ⁅G.signTwist (e i) (E i), G.signTwist (h j) (F j)⁆ x =
      (h j μ * e i (μ - α j)) • (E i (F j x) - F j (E i x)) := by
  have hF : F j x ∈ G.piece (μ - α j) := by
    simpa [sub_eq_add_neg] using (hEF.isHomogeneous_f j).map_mem hx
  rw [End.commutator_apply, G.signTwist_apply_of_mem _ _ hx, G.signTwist_apply_of_mem _ _ hx,
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, G.signTwist_apply_of_mem _ _ hF,
    G.signTwist_apply_of_mem _ _ ((hEF.isHomogeneous_e i).map_mem hx), smul_smul, smul_smul, ← hs,
    smul_sub]

/-- For `i ≠ j` the operators `Eᵢ` and `Fⱼ` with signs commute if the signs satisfy
`hⱼ(μ) eᵢ(μ - αⱼ) = eᵢ(μ) hⱼ(μ + αᵢ)`. -/
theorem lie_signTwist_of_ne (hEF : IsSignedChevalleyAction α p σ G E F) {i j : ι} (hij : i ≠ j)
    (hs : ∀ μ, h j μ * e i (μ - α j) = e i μ * h j (μ + α i)) :
    ⁅G.signTwist (e i) (E i), G.signTwist (h j) (F j)⁆ = 0 :=
  G.linearMap_ext fun μ x hx => by
    rw [hEF.lie_signTwist_apply_of_mem (hs μ) hx, hEF.e_f_of_ne hij, sub_self, smul_zero,
      LinearMap.zero_apply]

/-- If `pᵢ(αᵢ) = 2` and the signs satisfy `hᵢ(μ) eᵢ(μ - αᵢ) = σᵢ^(pᵢ(μ) - 1)`, then the commutator
of `Eᵢ` and `Fᵢ` with signs is multiplication by `pᵢ(μ)` on the piece of degree `μ`. -/
theorem lie_signTwist_self_apply (hEF : IsSignedChevalleyAction α p σ G E F) {i : ι}
    (hp : p i (α i) = 2) (hhe : ∀ μ, h i μ * e i (μ - α i) = σ i ^ (p i μ - 1)) (μ : Q) (x : V)
    (hx : x ∈ G.piece μ) :
    ⁅G.signTwist (e i) (E i), G.signTwist (h i) (F i)⁆ x = p i μ • x := by
  have heh : h i μ * e i (μ - α i) = e i μ * h i (μ + α i) := by
    have h₀ := hhe (μ + α i)
    rw [add_sub_cancel_right, map_add, hp, add_sub_right_comm, zpow_add, zpow_ofNat, Int.units_sq,
      mul_one] at h₀
    rw [hhe, mul_comm, h₀]
  rw [hEF.lie_signTwist_apply_of_mem heh hx, hEF.e_f_self hx, hhe, smul_smul, Int.units_mul_self,
    one_smul]

/-- **Removing the signs, if the higher Serre relations are known.** Let `Eᵢ` and `Fᵢ` satisfy the
relations between the Chevalley generators up to the signs `σᵢ` on a graded module over a
commutative ring, with `pᵢ(αⱼ) = Cᵢⱼ` and `Cᵢᵢ = 2`. Let `eᵢ` and `hᵢ` be sign-valued functions of
the degree with `hⱼ(μ) eᵢ(μ - αⱼ) = eᵢ(μ) hⱼ(μ + αᵢ)` for `i ≠ j` and
`hᵢ(μ) eᵢ(μ - αᵢ) = σᵢ^(pᵢ(μ) - 1)`. If the operators `eᵢ(μ) Eᵢ`, and the operators `hᵢ(μ) Fᵢ`,
satisfy the higher Serre relations for `C`, then they form a Serre system for `C` together with
their commutators. -/
theorem isSerreSystem_signTwist (hEF : IsSignedChevalleyAction α p σ G E F)
    (hC : ∀ i, C i i = 2) (hp : ∀ i j, p i (α j) = C i j)
    (hne : ∀ i j μ, i ≠ j → h j μ * e i (μ - α j) = e i μ * h j (μ + α i))
    (hhe : ∀ i μ, h i μ * e i (μ - α i) = σ i ^ (p i μ - 1))
    (hE : ∀ i j, (LieAlgebra.ad K _ (G.signTwist (e i) (E i)) ^ (-C i j).toNat)
      ⁅G.signTwist (e i) (E i), G.signTwist (e j) (E j)⁆ = 0)
    (hF : ∀ i j, (LieAlgebra.ad K _ (G.signTwist (h i) (F i)) ^ (-C i j).toNat)
      ⁅G.signTwist (h i) (F i), G.signTwist (h j) (F j)⁆ = 0) :
    IsSerreSystem K C (fun i => ⁅G.signTwist (e i) (E i), G.signTwist (h i) (F i)⁆)
      (fun i => G.signTwist (e i) (E i)) fun i => G.signTwist (h i) (F i) := by
  have hH (i : ι) := hEF.lie_signTwist_self_apply ((hp i i).trans (hC i)) (hhe i)
  refine ⟨fun i j => G.linearMap_ext fun μ x hx => ?_, fun _ => rfl,
    fun i j hij => hEF.lie_signTwist_of_ne hij fun μ => hne i j μ hij, fun i j => ?_, fun i j => ?_,
    hE, hF⟩
  · rw [End.commutator_apply, hH j μ x hx, hH i μ x hx, map_zsmul, map_zsmul, hH i μ x hx,
      hH j μ x hx, smul_comm, sub_self, LinearMap.zero_apply]
  · rw [((hEF.isHomogeneous_e j).signTwist (e j)).lie_eq_zsmul (hH i), hp]
  · rw [((hEF.isHomogeneous_f j).signTwist (h j)).lie_eq_zsmul (hH i), map_neg, hp, neg_smul]

/-- **Removing the signs.** Let `Eᵢ` and `Fᵢ` satisfy the relations between the Chevalley generators
up to the signs `σᵢ` on a torsion-free Noetherian graded module over a domain of characteristic
zero, with `pᵢ(αⱼ) = Cᵢⱼ` and `Cᵢᵢ = 2`. Let `eᵢ` and `hᵢ` be sign-valued functions of the degree
with `hⱼ(μ) eᵢ(μ - αⱼ) = eᵢ(μ) hⱼ(μ + αᵢ)` for `i ≠ j` and `hᵢ(μ) eᵢ(μ - αᵢ) = σᵢ^(pᵢ(μ) - 1)`. Then
the operators `eᵢ(μ) Eᵢ` and `hᵢ(μ) Fᵢ`, on the piece of degree `μ`, are part of a Serre system for
`C` in which `Hᵢ` is multiplication by `pᵢ(μ)` on the piece of degree `μ`. If the `αᵢ` are linearly
independent and the signs satisfy `σᵢ^(Cᵢⱼ) = σⱼ^(Cⱼᵢ)` for all `i` and `j`, such functions are
given by `LinearIndependent.exists_signs_mul_eq_zpow`. -/
theorem exists_isSerreSystem [IsDomain K] [CharZero K] [Module.IsTorsionFree K V] [IsNoetherian K V]
    (hEF : IsSignedChevalleyAction α p σ G E F) (hC : ∀ i, C i i = 2)
    (hp : ∀ i j, p i (α j) = C i j)
    (hne : ∀ i j μ, i ≠ j → h j μ * e i (μ - α j) = e i μ * h j (μ + α i))
    (hhe : ∀ i μ, h i μ * e i (μ - α i) = σ i ^ (p i μ - 1)) :
    ∃ H : ι → End K V, IsSerreSystem K C H (fun i => G.signTwist (e i) (E i))
      (fun i => G.signTwist (h i) (F i)) ∧ ∀ i μ, ∀ x ∈ G.piece μ, H i x = p i μ • x := by
  have hH (i : ι) := hEF.lie_signTwist_self_apply ((hp i i).trans (hC i)) (hhe i)
  refine ⟨_, .of_isNoetherian hC (fun _ => rfl)
    (fun i j hij => hEF.lie_signTwist_of_ne hij fun μ => hne i j μ hij) (fun i j => ?_)
    fun i j => ?_, hH⟩
  · rw [((hEF.isHomogeneous_e j).signTwist (e j)).lie_eq_zsmul (hH i), hp]
  · rw [((hEF.isHomogeneous_f j).signTwist (h j)).lie_eq_zsmul (hH i), map_neg, hp, neg_smul]

end IsSignedChevalleyAction

end TauCeti
