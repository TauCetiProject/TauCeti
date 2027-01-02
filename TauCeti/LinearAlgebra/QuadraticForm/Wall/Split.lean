/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Group
public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Restrict
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.BilinearForm.Modular
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Lowering the rank of Wall forms over the integers

A vector of a Wall form is *isotropic* when the refinement vanishes on it; this is stronger than
`λ x x = 0`, which holds for every vector when `ε = -1`. A Wall form over `ℤ` with an isotropic
vector `x` pairing to one with some vector has the same Wall class as a form of rank two less.
Consequently a homomorphism out of the Wall group is injective as soon as every form of positive
rank in its kernel has such a vector.

## Main results

* `TauCeti.WallQuadraticForm.exists_wallClass_eq_of_isotropic`: a vector `x` with
  `Q.refinement x = 0` pairing to one with some vector lowers the rank by two without changing
  the class.
* `TauCeti.wallFormGroup.injective_of_exists_isotropic`.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition, Lemma 5.3.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter I, §3.
-/

public section

open Module

namespace TauCeti
namespace WallQuadraticForm

section Integral
variable {ε : ℤˣ} {M : Type*} [AddCommGroup M]

/-- A pair pairing to one whose first vector has vanishing refinement is linearly independent,
and the pairing is perfect on its span. -/
private theorem linearIndependent_and_isPerfPair_span (Q : WallQuadraticForm ℤ (ε : ℤ) M)
    {x y : M} (hxy : Q.pairing x y = 1) (hx : Q.refinement x = 0) :
    LinearIndependent ℤ ![x, y] ∧ (Q.pairing.restrict (Submodule.span ℤ {x, y})).IsPerfPair := by
  have hyx : Q.pairing y x = ε := by rw [Q.pairing_swap, hxy, mul_one]
  rw [← Matrix.range_cons_cons_empty x y ![]]
  exact LinearMap.BilinForm.linearIndependent_and_isPerfPair_restrict_span_pair
    (Q.pairing_self_eq_zero_of_refinement_eq_zero hx) (by rw [hxy]; exact isUnit_one)
    (by rw [hyx]; exact ε.isUnit)

/-- The pairing is perfect on the span of a pair pairing to one whose first vector has vanishing
refinement. -/
private theorem bijective_pairing_span (Q : WallQuadraticForm ℤ (ε : ℤ) M) {x y : M}
    (hxy : Q.pairing x y = 1) (hx : Q.refinement x = 0) :
    Function.Bijective (Q.pairing.restrict (Submodule.span ℤ {x, y})) :=
  (Q.linearIndependent_and_isPerfPair_span hxy hx).2.bijective_left

/-- A pair pairing to one whose first vector has vanishing refinement spans a submodule of rank
two. -/
private theorem finrank_span_pair (Q : WallQuadraticForm ℤ (ε : ℤ) M) {x y : M}
    (hxy : Q.pairing x y = 1) (hx : Q.refinement x = 0) :
    finrank ℤ (Submodule.span ℤ {x, y}) = 2 := by
  rw [← Matrix.range_cons_cons_empty x y ![],
    finrank_span_eq_card (Q.linearIndependent_and_isPerfPair_span hxy hx).1, Fintype.card_fin]

/-- In the span of `x` and `y`, the lines through `x` and `y` are complementary when `x` pairs to
one with `y` and `y` pairs to zero with itself. -/
private theorem isCompl_span_singleton_span_pair (Q : WallQuadraticForm ℤ (ε : ℤ) M) {x y : M}
    (hxy : Q.pairing x y = 1) (hyy : Q.pairing y y = 0) (x' y' : Submodule.span ℤ {x, y})
    (hx' : (x' : M) = x) (hy' : (y' : M) = y) : IsCompl (ℤ ∙ x') (ℤ ∙ y') := by
  refine ⟨Submodule.disjoint_def.2 fun n hn hn' ↦ ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun n _ ↦ ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hn
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hn'
    have h := congr_arg (fun m : Submodule.span ℤ {x, y} ↦ Q.pairing (m : M) y) hb
    simp only [Submodule.coe_smul, hx', hy', map_smul, LinearMap.smul_apply, hyy, hxy,
      smul_eq_mul, mul_one] at h
    rw [← h, mul_zero, zero_smul]
  · obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 n.property
    rw [show n = a • x' + b • y' from Subtype.ext (by
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, hx', hy', h])]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- The span of a pair pairing to one on which the refinement vanishes is hyperbolic: its class
vanishes. -/
private theorem wallClass_restrict_span (Q : WallQuadraticForm ℤ (ε : ℤ) M) [Module.Free ℤ M]
    [Module.Finite ℤ M] {x y : M} (hxy : Q.pairing x y = 1) (hx : Q.refinement x = 0)
    (hy : Q.refinement y = 0) :
    wallClass (Q.restrict _ (Q.bijective_pairing_span hxy hx)) = 0 := by
  have hxx := Q.pairing_self_eq_zero_of_refinement_eq_zero hx
  have hyy := Q.pairing_self_eq_zero_of_refinement_eq_zero hy
  set N := Submodule.span ℤ {x, y}
  set x' : N := ⟨x, Submodule.subset_span (Set.mem_insert _ _)⟩
  set y' : N := ⟨y, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  set Q' := Q.restrict N (Q.bijective_pairing_span hxy hx)
  have hc := Q.isCompl_span_singleton_span_pair hxy hyy x' y' rfl rfl
  -- A vector orthogonal to itself spans a line orthogonal to itself.
  have hiso {v : N} (hv : Q.pairing v v = 0) : ℤ ∙ v ≤ Q'.pairing.orthogonal (ℤ ∙ v) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 <|
      LinearMap.BilinForm.self_mem_orthogonal_span_singleton _ <| by
        simpa only [Q', restrict_pairing_apply] using hv
  have hL : Q'.IsLagrangian (Submodule.span ℤ {x'}) := by
    refine ⟨⟨⟨_, hc⟩, LinearMap.BilinForm.orthogonal_eq_of_isCompl
      (LinearMap.IsPerfPair.separatingRight Q'.isPerfPair_pairing) hc.symm (hiso hyy)
      (hiso hxx)⟩, fun n hn ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hn
    have h' : Q'.refinement x' = 0 := by simpa only [Q', restrict_refinement] using hx
    rw [QuadraticMap.map_smul, h', smul_zero]
  exact hL.wallClass_eq_zero

/-- A form with a vector `x` such that `Q.refinement x = 0` and `x` pairs to one with some vector
has the same Wall class as a form of rank two less. -/
theorem exists_wallClass_eq_of_isotropic (Q : WallQuadraticForm ℤ (ε : ℤ) M) [Module.Free ℤ M]
    [Module.Finite ℤ M] {x y : M} (hxy : Q.pairing x y = 1) (hx : Q.refinement x = 0) :
    ∃ (n : ℕ) (S : WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ)),
      n + 2 = finrank ℤ M ∧ wallClass S = wallClass Q := by
  obtain ⟨z, hxz, hz⟩ := Q.exists_isotropic_pair hxy hx
  have hN := Q.bijective_pairing_span hxz hx
  set N := Submodule.span ℤ {x, z}
  set S := Q.restrict _ (Q.bijective_pairing_orthogonal N hN)
  refine ⟨_, S.map (finBasis ℤ _).equivFun, ?_, ?_⟩
  · have h : finrank ℤ N + finrank ℤ (Q.pairing.orthogonal N) = finrank ℤ M := by
      rw [← finrank_prod]
      exact (Submodule.prodEquivOfIsCompl _ _
        (Q.isCompl_orthogonal_of_bijective N hN)).finrank_eq
    have h2 : finrank ℤ N = 2 := Q.finrank_span_pair hxz hx
    omega
  · have h1 : wallClass (S.map (finBasis ℤ _).equivFun) = wallClass S :=
      (Equivalent.wallClass_eq ⟨S.isometryEquivMap _⟩).symm
    have h2 : wallClass ((Q.restrict N hN).prod S) = wallClass Q :=
      (Q.equivalent_restrict_prod_orthogonal N hN).wallClass_eq
    rw [h1, ← h2, wallClass_prod, Q.wallClass_restrict_span hxz hx hz, zero_add]

end Integral
end WallQuadraticForm

namespace wallFormGroup
open WallQuadraticForm

variable {ε : ℤˣ} {A : Type*} [AddCommMonoid A]

/-- A homomorphism out of the Wall group is injective if every form `Q` of positive rank in its
kernel has a vector `x` with `Q.refinement x = 0` pairing to one with some vector. -/
theorem injective_of_exists_isotropic (f : wallFormGroup ε →+ A)
    (h : ∀ (n : ℕ) (Q : WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ)), 0 < n → f (wallClass Q) = 0 →
      ∃ x y, Q.pairing x y = 1 ∧ Q.refinement x = 0) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun a ha ↦ ?_
  obtain ⟨n, Q, rfl⟩ := exists_wallClass_eq a
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (Q.isLagrangian_of_subsingleton ⊥).wallClass_eq_zero
    · obtain ⟨x, y, hxy, hx⟩ := h n Q hn ha
      obtain ⟨m, S, hm, hS⟩ := Q.exists_wallClass_eq_of_isotropic hxy hx
      rw [finrank_fin_fun] at hm
      rw [← hS] at ha ⊢
      exact ih m (by omega) S ha

end wallFormGroup
end TauCeti
