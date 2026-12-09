/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# The tropical vertex action on monoid algebras

On the monoid algebra of any exponent monoid containing the allowed degrees, a homogeneous
logarithmic field acts by its character evaluated on the spatial projection of an exponent.
In particular the action on the positive monoid algebra can have a kernel. The action is a Lie
homomorphism and a field of degree `n` shifts each coefficient by `n`.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Coefficient.lean` at commit `b8e87a259d4a511370e5f8365cc9bc604614d979`
(Apache 2.0). Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

noncomputable section

open AddMonoidAlgebra
open scoped DirectSum

namespace TauCeti.TropicalVertex

variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (Q : AddSubmonoid Γ)

private def characterDerivation (n : Γ) : characters d ρ R n →ₗ[R] Derivation R R[Q] R[Q] := by
  classical
  let pull : characters d ρ R n →ₗ[R] (Q →+ R) :=
    { toFun := fun m ↦ m.val.comp (ρ.comp Q.subtype)
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  exact if hn : n ∈ Q then
    (monomialDerivation (⟨n, hn⟩ : Q)).comp pull else 0

private def actionLinear : tropicalVertexLieAlgebra R d ρ →ₗ[R] Derivation R R[Q] R[Q] := by
  classical
  exact (DirectSum.toModule R Γ _ (characterDerivation d ρ Q)).comp (sumEquiv d ρ).symm.toLinearMap

private theorem actionLinear_single_of_mem {n : Γ} (hn : n ∈ Q) (m : characters d ρ R n) :
    actionLinear d ρ Q (single d ρ n m) =
      monomialDerivation (⟨n, hn⟩ : Q) (m.val.comp (ρ.comp Q.subtype)) := by
  classical
  have he : (sumEquiv d ρ).symm (single d ρ n m) = DirectSum.lof R Γ _ n m := by
    apply (sumEquiv d ρ).injective
    simp [DirectSum.lof_eq_of]
  rw [actionLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, DirectSum.toModule_lof]
  simp [characterDerivation, hn]

private theorem actionLinear_lie_single (hQ : d.monoid ≤ Q) (n n' : Γ)
    (m : characters d ρ R n) (m' : characters d ρ R n') :
    actionLinear d ρ Q ⁅single d ρ n m, single d ρ n' m'⁆ =
      ⁅actionLinear d ρ Q (single d ρ n m), actionLinear d ρ Q (single d ρ n' m')⁆ := by
  by_cases hn : n ∈ Q
  swap
  · have hm : m = 0 := Subtype.ext (by
      simpa only [characters_eq_bot d ρ (Or.inl (fun h ↦ hn (hQ h))),
        Submodule.mem_bot, ZeroMemClass.coe_zero] using m.property)
    simp only [hm, map_zero, zero_lie]
    exact (zero_lie _).symm
  by_cases hn' : n' ∈ Q
  swap
  · have hm' : m' = 0 := Subtype.ext (by
      simpa only [characters_eq_bot d ρ (Or.inl (fun h ↦ hn' (hQ h))),
        Submodule.mem_bot, ZeroMemClass.coe_zero] using m'.property)
    simp only [hm', map_zero, lie_zero]
    exact (lie_zero (M := Derivation R R[Q] R[Q])
      (actionLinear d ρ Q (single d ρ n m))).symm
  rw [lie_single_single, actionLinear_single_of_mem d ρ Q (Q.add_mem hn hn'),
    actionLinear_single_of_mem d ρ Q hn, actionLinear_single_of_mem d ρ Q hn',
    lie_monomialDerivation]
  congr 1
  ext p
  simp

/-- The action of the tropical vertex Lie algebra on a coefficient monoid algebra. -/
def action (hQ : d.monoid ≤ Q) :
    tropicalVertexLieAlgebra R d ρ →ₗ⁅R⁆ Derivation R R[Q] R[Q] where
  __ := actionLinear d ρ Q
  map_lie' := by
    classical
    intro x y
    simp only [LinearMap.toFun_eq_coe]
    induction x using DirectSum.Decomposition.inductionOn (grading (R := R) d ρ) with
    | zero => simp
    | add x x' h h' => simp [add_lie, h, h']
    | @homogeneous n x =>
      obtain ⟨m, hm⟩ := (mem_grading_iff d ρ).mp x.property
      rw [← hm]
      induction y using DirectSum.Decomposition.inductionOn (grading (R := R) d ρ) with
      | zero => simp
      | add y y' h h' => simp [lie_add, h, h']
      | @homogeneous n' y =>
        obtain ⟨m', hm'⟩ := (mem_grading_iff d ρ).mp y.property
        rw [← hm']
        exact actionLinear_lie_single d ρ Q hQ n n' m m'

private theorem action_apply (hQ : d.monoid ≤ Q) (x : tropicalVertexLieAlgebra R d ρ) :
    action d ρ Q hQ x = actionLinear d ρ Q x := (rfl)

/-- On a monomial the homogeneous action evaluates the character on the spatial exponent and
shifts the degree by that of the acting field. -/
@[simp]
theorem action_single_apply (hQ : d.monoid ≤ Q) {n : Γ} (hn : n ∈ Q)
    (m : characters d ρ R n) (p : Q) (r : R) :
    action d ρ Q hQ (single d ρ n m) (AddMonoidAlgebra.single p r) =
      AddMonoidAlgebra.single (⟨n, hn⟩ + p : Q) (m.val (ρ p.val) * r) := by
  rw [action_apply, actionLinear_single_of_mem d ρ Q hn]
  exact monomialDerivation_single _ _ _ _

/-- The action of a homogeneous field on a homogeneous coefficient adds their degrees. -/
theorem action_mem_grade (hQ : d.monoid ≤ Q) {n : Γ} (hn : n ∈ Q)
    {x : tropicalVertexLieAlgebra R d ρ} (hx : x ∈ grading d ρ n)
    {p : Q} {a : R[Q]} (ha : a ∈ AddMonoidAlgebra.grade R p) :
    action d ρ Q hQ x a ∈ AddMonoidAlgebra.grade R (⟨n, hn⟩ + p : Q) := by
  obtain ⟨m, rfl⟩ := (mem_grading_iff d ρ).mp hx
  obtain ⟨r, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' R p a).mp ha
  rw [lsingle_apply, action_single_apply d ρ Q hQ hn]
  exact single_mem_grade _ _

end TauCeti.TropicalVertex
