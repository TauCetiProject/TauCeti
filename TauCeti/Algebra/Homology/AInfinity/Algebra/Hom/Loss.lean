/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Component
public import TauCeti.LinearAlgebra.TensorCoalgebra.EnergyLoss

/-!
# Morphisms of `A∞` algebras of finite energy loss

Let `F` and `G` be real-indexed energy filtrations of the carriers of `A∞` algebras `A` and `B`.
An `A∞` morphism `f : A ⟶ B` has **loss** `C = (C k)ₖ` when each of its suspended Taylor
components lowers energy by at most `C k`: for the suspended component `f_k` of arity `k`,

`ν(f_k(a₁, …, a_k)) ≥ ν(a₁) + ⋯ + ν(a_k) - C k`

(`TauCeti.AInfinityHom.HasLoss`). Equivalently, the suspended `f_k` maps the tensor power of the
filtration into the target filtration shifted by `C k`. When every `F c` is a graded submodule,
the unsuspended components satisfy the same bound (see below). Loss zero is the usual condition
on a filtered `A∞` morphism. A positive loss is what comparison maps between Floer complexes built
from different Hamiltonians have: their components lower the action filtration by a bounded
amount.

The definition is stated on the suspended Taylor map; it is the homogeneity of the suspended
components for the real gradings by `F` and `G`, of degree `-C k`
(`TauCeti.AInfinityHom.hasLoss_iff_isHomogeneous_suspendedComponent`). When the filtration of the
source is by graded submodules, the unsuspended components satisfy the same bound
(`TauCeti.AInfinityHom.HasLoss.isHomogeneous_component`), since the suspension signs preserve
every graded submodule.

The components of a composite `g ∘ f` are sums, over the compositions `(i₁, …, i_j)` of `k`, of
`g_j(f_{i₁}, …, f_{i_j})`. So if `f` has loss `C` and `g` has loss `C'`, then `g ∘ f` has loss

`C'' k = max_{(i₁, …, i_j)} (C' j + C i₁ + ⋯ + C i_j)`

(`TauCeti.AInfinityHom.HasLoss.comp`, with `C''` given by `TauCeti.compositeLoss`). On linear parts
the losses add, `C''₁ = C'₁ + C₁`, and in arity two `C''₂ = max (C'₁ + C₂) (C'₂ + 2 C₁)`. The
identity has loss zero (`TauCeti.AInfinityHom.hasLoss_id`).

## Main definitions

* `TauCeti.AInfinityHom.HasLoss`: an `A∞` morphism of loss `C`.

## Main results

* `TauCeti.AInfinityHom.hasLoss_iff_isHomogeneous_suspendedComponent`: loss `C` is homogeneity of
  degree `-C k` of the suspended components.
* `TauCeti.AInfinityHom.HasLoss.isHomogeneous_component`: when the source filtration is by graded
  submodules, the unsuspended components lower energy by at most the loss.
* `TauCeti.AInfinityHom.HasLoss.linearPart_mem`: the linear part lowers energy by at most `C 1`.
* `TauCeti.AInfinityHom.hasLoss_id`: the identity has loss zero.
* `TauCeti.AInfinityHom.HasLoss.comp`: composites have the loss `TauCeti.compositeLoss C' C`.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Chapter 3, for
  filtered `A∞` algebras and their homomorphisms.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.4, for the components
  of a composite of `A∞` morphisms as a sum over the cuts of a word.
-/

public section

namespace TauCeti

universe uR uA uB uD

namespace AInfinityHom

variable {R : Type uR} {A : Type uA} {B : Type uB} {D : Type uD} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
  {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B} {DD : AInfinityAlgebra R D}
  {F : ℝ → Submodule R A} {G : ℝ → Submodule R B} {H : ℝ → Submodule R D} {C C' : ℕ → ℝ}

variable (F G) in
/-- An `A∞` morphism has **loss** `C` from the energy filtration `F` to `G` when its suspended
Taylor components lower energy by at most `C k` on the words of length `k`: for `aᵢ ∈ F eᵢ`, the
value on `a₁ ⋯ a_k` lies in `G (e₁ + ⋯ + e_k - C k)`. -/
def HasLoss (C : ℕ → ℝ) (f : AInfinityHom AA BB) : Prop :=
  ReducedTensorWords.HasLoss F G C f.taylor

/-- Unfolding `TauCeti.AInfinityHom.HasLoss`: the suspended Taylor map has loss `C`. -/
theorem hasLoss_def {f : AInfinityHom AA BB} :
    f.HasLoss F G C ↔ ReducedTensorWords.HasLoss F G C f.taylor :=
  Iff.rfl

/-- An `A∞` morphism has loss `C` exactly when its suspended component of arity `k` is homogeneous
of degree `-C k` for the real gradings by the energy filtrations. -/
theorem hasLoss_iff_isHomogeneous_suspendedComponent {f : AInfinityHom AA BB} :
    f.HasLoss F G C ↔
      ∀ k, (f.suspendedComponent k).IsHomogeneous (fun _ ↦ F) G (-C k) := by
  rw [hasLoss_def, ReducedTensorWords.hasLoss_iff]
  refine ⟨fun hf k ↦ ?_, fun hf k hk x e hx ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [suspendedComponent_zero]
      exact MultilinearMap.isHomogeneous_zero _ _ _
    · refine MultilinearMap.isHomogeneous_def.2 fun e x hx ↦ ?_
      rw [suspendedComponent_apply f k hk, ← sub_eq_add_neg]
      exact hf k hk x e hx
  · rw [sub_eq_add_neg, ← suspendedComponent_apply f k hk]
    exact (hf k).map_mem e x hx

/-- **The energy bound of the components.** If an `A∞` morphism has loss `C` and the filtration of
the source is by graded submodules, then its unsuspended component of arity `k` lowers energy by at
most `C k`: `ν(f_k(a₁, …, a_k)) ≥ ν(a₁) + ⋯ + ν(a_k) - C k`. -/
theorem HasLoss.isHomogeneous_component {f : AInfinityHom AA BB} (hf : f.HasLoss F G C)
    (hF : ∀ c, DirectSum.SetLike.IsHomogeneous AA.grading.piece (F c)) (k : ℕ) :
    (f.component k).IsHomogeneous (fun _ ↦ F) G (-C k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [component_zero]
    exact MultilinearMap.isHomogeneous_zero _ _ _
  refine MultilinearMap.isHomogeneous_def.2 fun e x hx ↦ ?_
  rw [component_apply f k hk, ← sub_eq_add_neg]
  exact ReducedTensorWords.hasLoss_iff.1 hf k hk _ e fun i ↦
    AA.grading.koszulTwist_mem_of_isHomogeneous (hF _) _ (hx i)

/-- The linear part of an `A∞` morphism of loss `C` lowers energy by at most `C 1`. -/
theorem HasLoss.linearPart_mem {f : AInfinityHom AA BB} (hf : f.HasLoss F G C) {a : A} {c : ℝ}
    (ha : a ∈ F c) : f.linearPart a ∈ G (c - C 1) := by
  have h := ReducedTensorWords.hasLoss_iff.1 hf 1 one_pos (fun _ ↦ a) (fun _ ↦ c) fun _ ↦ ha
  rw [ReducedTensorWords.of_one_tprod] at h
  simpa [linearPart_apply] using h

/-- An `A∞` morphism of loss `C` has every larger loss, for a decreasing filtration of the
target. -/
theorem HasLoss.mono {f : AInfinityHom AA BB} (hf : f.HasLoss F G C) (hG : Antitone G)
    {C'' : ℕ → ℝ} (hC : C ≤ C'') : f.HasLoss F G C'' :=
  ReducedTensorWords.HasLoss.mono hf hG hC

variable (F) in
/-- The identity `A∞` morphism has loss zero. -/
theorem hasLoss_id : (AInfinityHom.id AA).HasLoss F F 0 := by
  rw [hasLoss_def, taylor_id]
  exact ReducedTensorWords.hasLoss_letter

/-- **Composite losses.** If `f` has loss `C` and `g` has loss `C'`, then `g ∘ f` has loss
`C'' k = max (C' j + C i₁ + ⋯ + C i_j)` over the compositions `(i₁, …, i_j)` of `k`
(`TauCeti.compositeLoss`), for a decreasing filtration of the final target. -/
theorem HasLoss.comp {g : AInfinityHom BB DD} {f : AInfinityHom AA BB} (hg : g.HasLoss G H C')
    (hf : f.HasLoss F G C) (hH : Antitone H) :
    (g.comp f).HasLoss F H (compositeLoss C' C) := by
  rw [hasLoss_def, taylor_comp, barMap_eq_coalgHom]
  exact ReducedTensorWords.HasLoss.comp_coalgHom hg hf hH

end AInfinityHom

end TauCeti
