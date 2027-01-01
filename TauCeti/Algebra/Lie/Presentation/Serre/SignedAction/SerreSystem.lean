/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.Algebra.Lie.Presentation.Serre.SignedAction
public import TauCeti.Algebra.Module.GradedModule.SignTwist
import TauCeti.Algebra.Lie.Graded.Endomorphism
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.Presentation.Serre.Noetherian

/-!
# Removing the signs from an action of the Chevalley generators

Let `V` be a module over a ring, graded by an abelian group `Q`, with operators `Eᵢ` and
`Fᵢ` that satisfy the relations between the Chevalley generators `eᵢ` and `fⱼ` up to signs `σᵢ`
(`TauCeti.IsSignedChevalleyAction`), for degrees `αᵢ` and additive maps `pᵢ : Q → ℤ`. Let
`pᵢ(αⱼ) = Cᵢⱼ` for an integer matrix `C` with diagonal entries `2`.

Change the signs of `Eᵢ` and `Fᵢ` on each graded piece. If this cancels the signs `σᵢ` and the new
`Eᵢ` and `Fⱼ` commute for `i ≠ j`, then the commutator `Hᵢ` of the new `Eᵢ` and `Fᵢ` is
multiplication by `pᵢ(μ)` in degree `μ`. Over a commutative ring all relations of a Serre system for
`C` hold then, except possibly the higher Serre relations.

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

variable {ι K Q V : Type*} [AddCommGroup Q] [DecidableEq Q] [AddCommGroup V]

namespace IsSignedChevalleyAction

variable {C : Matrix ι ι ℤ} {α : ι → Q} {p : ι → Q →+ ℤ} {σ : ι → ℤˣ} {e h : ι → Q → ℤˣ}

section Ring

variable [Ring K] [Module K V] {G : InternalGrading K V Q} {E F : ι → End K V}

/-- For `i ≠ j` the operators `Eᵢ` and `Fⱼ` with signs commute if the signs satisfy
`hⱼ(μ) eᵢ(μ - αⱼ) = eᵢ(μ) hⱼ(μ + αᵢ)`. -/
theorem lie_signTwist_of_ne (hEF : IsSignedChevalleyAction α p σ G E F) {i j : ι} (hij : i ≠ j)
    (hs : ∀ μ, h j μ * e i (μ - α j) = e i μ * h j (μ + α i)) :
    ⁅G.signTwist (e i) (E i), G.signTwist (h j) (F j)⁆ = 0 :=
  G.linearMap_ext fun μ x hx => by
    rw [(hEF.isHomogeneous_e i).lie_signTwist_apply (hEF.isHomogeneous_f j)
      (by rw [← sub_eq_add_neg, hs]) hx, End.commutator_apply, hEF.e_f_of_ne hij, sub_self,
      smul_zero, LinearMap.zero_apply]

/-- If `pᵢ(αᵢ) = 2` and the signs satisfy `hᵢ(μ) eᵢ(μ - αᵢ) = σᵢ^(pᵢ(μ) - 1)`, then the commutator
of `Eᵢ` and `Fᵢ` with signs is multiplication by `pᵢ(μ)` on the piece of degree `μ`. -/
theorem lie_signTwist_self_apply (hEF : IsSignedChevalleyAction α p σ G E F) {i : ι}
    (hp : p i (α i) = 2) (hhe : ∀ μ, h i μ * e i (μ - α i) = σ i ^ (p i μ - 1)) (μ : Q) (x : V)
    (hx : x ∈ G.piece μ) :
    ⁅G.signTwist (e i) (E i), G.signTwist (h i) (F i)⁆ x = p i μ • x := by
  have heh : σ i ^ (p i μ - 1) = e i μ * h i (μ + α i) := by
    have h₀ := hhe (μ + α i)
    rw [add_sub_cancel_right, map_add, hp, add_sub_right_comm, zpow_add, zpow_ofNat, Int.units_sq,
      mul_one] at h₀
    rw [← h₀, mul_comm]
  rw [(hEF.isHomogeneous_e i).lie_signTwist_apply (hEF.isHomogeneous_f i)
    (by rw [← sub_eq_add_neg, hhe, heh]) hx, End.commutator_apply, hEF.e_f_self hx,
    ← sub_eq_add_neg, hhe, smul_smul, Int.units_mul_self, one_smul]

end Ring

variable [CommRing K] [Module K V] {G : InternalGrading K V Q} {E F : ι → End K V}

/-- If `Hᵢ` is multiplication by `pᵢ(μ)` in degree `μ`, then `Eⱼ` and `Fⱼ` with signs have the
weights `Cᵢⱼ` and `-Cᵢⱼ` for `Hᵢ`. -/
private theorem lie_signTwist_eq_zsmul (hEF : IsSignedChevalleyAction α p σ G E F)
    (hp : ∀ i j, p i (α j) = C i j) {H : ι → End K V}
    (hH : ∀ i μ, ∀ x ∈ G.piece μ, H i x = p i μ • x) (i j : ι) :
    ⁅H i, G.signTwist (e j) (E j)⁆ = C i j • G.signTwist (e j) (E j) ∧
      ⁅H i, G.signTwist (h j) (F j)⁆ = -(C i j • G.signTwist (h j) (F j)) := by
  rw [((hEF.isHomogeneous_e j).signTwist (e j)).lie_eq_smul (hH i),
    ((hEF.isHomogeneous_f j).signTwist (h j)).lie_eq_smul (hH i), map_neg, hp, neg_smul]
  exact ⟨rfl, rfl⟩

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
  have hw := hEF.lie_signTwist_eq_zsmul (e := e) (h := h) hp hH
  refine ⟨fun i j => ?_, fun _ => rfl,
    fun i j hij => hEF.lie_signTwist_of_ne hij fun μ => hne i j μ hij, fun i j => (hw i j).1,
    fun i j => (hw i j).2, hE, hF⟩
  -- `Hⱼ = [Eⱼ, Fⱼ]`, and the weights of `Eⱼ` and `Fⱼ` for `Hᵢ` add up to zero.
  rw [leibniz_lie, (hw i j).1, (hw i j).2, smul_lie, lie_neg, lie_smul, add_neg_cancel]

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
  have hw := hEF.lie_signTwist_eq_zsmul (e := e) (h := h) hp hH
  exact ⟨_, .of_isNoetherian hC (fun _ => rfl)
    (fun i j hij => hEF.lie_signTwist_of_ne hij fun μ => hne i j μ hij) (fun i j => (hw i j).1)
    fun i j => (hw i j).2, hH⟩

end IsSignedChevalleyAction

end TauCeti
