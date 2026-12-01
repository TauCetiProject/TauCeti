/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Map
import TauCeti.LinearAlgebra.SymmetricAlgebra.Powers

/-!
# Symmetrization of products, up to lower PBW degree

Let `L` be a Lie algebra over a commutative `ℚ`-algebra `R`, and let
`TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationMap R L : S(L) → U(L)` be the symmetrization
map. It is linear but not multiplicative. This file shows that it is multiplicative up to lower
PBW degree: its leading symbols multiply.

* On a word `ι x₁ ⋯ ι xₙ` of `S(L)`, symmetrization returns the ordered product
  `ι x₁ ⋯ ι xₙ` of `U(L)` up to PBW degree strictly less than `n`
  (`pbwSymmetrizationMap_prod_map_ι_sub_mem_pbwFiltrationPrevious`).
* If `p` and `q` have degrees at most `i` and `j`, then
  `sym (p * q) - sym p * sym q` has PBW degree strictly less than `i + j`
  (`TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationMap_mul_sub_mem_pbwFiltrationPrevious`).

For an abelian Lie algebra, symmetrization is the algebra isomorphism `S(L) ≃ₐ U(L)`
(`TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationMap_eq_symmetricAlgebraEquiv`).
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v

variable (R : Type u) (L : Type v) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι R (L := L)
local notation "F" => TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι R L)

omit [Algebra ℚ R] in
/-- The preceding PBW filtration is monotone. -/
theorem pbwFiltrationPrevious_mono {i j : ℕ} (h : i ≤ j) :
    pbwFiltrationPrevious R L i ≤ pbwFiltrationPrevious R L j := by
  rcases i with _ | i
  · simp
  · rcases j with _ | j
    · omega
    · rw [pbwFiltrationPrevious_succ, pbwFiltrationPrevious_succ]
      exact pbwFiltration_mono R L (by omega)

/-- **Symmetrization of a word is the ordered product up to lower degree**: on the product of the
symmetric generators `ι x` for `x` in a list `l`, symmetrization returns the ordered product of the
enveloping generators up to PBW degree strictly less than the length of `l`. -/
theorem pbwSymmetrizationMap_prod_map_ι_sub_mem_pbwFiltrationPrevious (l : List L) :
    pbwSymmetrizationMap R L (l.map (SymmetricAlgebra.ι R L)).prod - (l.map ι).prod ∈
      pbwFiltrationPrevious R L l.length := by
  obtain ⟨n, x, rfl⟩ : ∃ n, ∃ x : Fin n → L, l = List.ofFn x :=
    ⟨l.length, fun i ↦ l[(i : ℕ)], List.ofFn_getElem.symm⟩
  have h := pbwSymmetrization_tprod_sub_mem_pbwFiltrationPrevious R L n
    (IsUnit.natCast_factorial_of_algebra ℚ (A := R) n) x
  rw [pbwSymmetrization_tprod_rat] at h
  rw [List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.length_ofFn, Function.comp_def,
    Function.comp_def, pbwSymmetrizationMap_prod_ι]
  exact h

/-- Symmetrization of a product of two words agrees with the product of their symmetrizations up
to lower degree. -/
private theorem pbwSymmetrizationMap_prod_mul_prod_sub_mem_pbwFiltrationPrevious
    (l₁ l₂ : List L) :
    pbwSymmetrizationMap R L ((l₁.map (SymmetricAlgebra.ι R L)).prod *
        (l₂.map (SymmetricAlgebra.ι R L)).prod) -
      pbwSymmetrizationMap R L (l₁.map (SymmetricAlgebra.ι R L)).prod *
        pbwSymmetrizationMap R L (l₂.map (SymmetricAlgebra.ι R L)).prod ∈
      pbwFiltrationPrevious R L (l₁.length + l₂.length) := by
  have h₁₂ := pbwSymmetrizationMap_prod_map_ι_sub_mem_pbwFiltrationPrevious R L (l₁ ++ l₂)
  rw [List.map_append, List.prod_append, List.map_append, List.prod_append,
    List.length_append] at h₁₂
  -- replace both symmetrized factors by the corresponding ordered products
  have hprod := prod_map_sub_prod_map_mem_pbwFiltrationPrevious R L [l₁, l₂]
    (f := fun l ↦ (l.map ι).prod)
    (g := fun l ↦ pbwSymmetrizationMap R L (l.map (SymmetricAlgebra.ι R L)).prod)
    (n := List.length)
    (fun l _ ↦ prod_map_ι_mem_pbwFiltration R L le_rfl)
    (fun l _ ↦ by
      rw [← neg_sub]
      exact neg_mem (pbwSymmetrizationMap_prod_map_ι_sub_mem_pbwFiltrationPrevious R L l))
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero] at hprod
  have := add_mem h₁₂ hprod
  rwa [sub_add_sub_cancel] at this

/-- **Symmetrization is multiplicative up to lower degree**: if `p` and `q` have degrees at most
`i` and `j`, then `sym (p * q) - sym p * sym q` has PBW degree strictly less than `i + j`. -/
theorem pbwSymmetrizationMap_mul_sub_mem_pbwFiltrationPrevious {i j : ℕ}
    {p q : SymmetricAlgebra R L} (hp : p ∈ F i) (hq : q ∈ F j) :
    pbwSymmetrizationMap R L (p * q) - pbwSymmetrizationMap R L p * pbwSymmetrizationMap R L q ∈
      pbwFiltrationPrevious R L (i + j) := by
  let s := pbwSymmetrizationMap R L
  -- first `q` a word, `p` arbitrary of degree at most `i`
  have hword (l₂ : List L) (hl₂ : l₂.length ≤ j) :
      F i ≤ (pbwFiltrationPrevious R L (i + j)).comap
        (s ∘ₗ LinearMap.mulRight R (l₂.map (SymmetricAlgebra.ι R L)).prod -
          LinearMap.mulRight R (s (l₂.map (SymmetricAlgebra.ι R L)).prod) ∘ₗ s) := by
    refine (TauCeti.Algebra.wordFiltration_le_iff _).2 fun l₁ hl₁ ↦ ?_
    simpa only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply] using pbwFiltrationPrevious_mono R L (by omega)
        (pbwSymmetrizationMap_prod_mul_prod_sub_mem_pbwFiltrationPrevious R L l₁ l₂)
  have hq' : F j ≤ (pbwFiltrationPrevious R L (i + j)).comap
      (s ∘ₗ LinearMap.mulLeft R p - LinearMap.mulLeft R (s p) ∘ₗ s) := by
    refine (TauCeti.Algebra.wordFiltration_le_iff _).2 fun l₂ hl₂ ↦ ?_
    simpa only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply] using hword l₂ hl₂ hp
  simpa only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply] using hq' hq

/-- **For an abelian Lie algebra, symmetrization is the isomorphism `S(L) ≃ₐ U(L)`**: both send a
power `ι x ^ n` to `ι x ^ n`. -/
theorem pbwSymmetrizationMap_eq_symmetricAlgebraEquiv [IsLieAbelian L] :
    pbwSymmetrizationMap R L = (symmetricAlgebraEquiv R L).toLinearMap :=
  TauCeti.SymmetricAlgebra.linearMap_ext_ι_pow R L fun x n ↦ by
    simp [pbwSymmetrizationMap_ι_pow]

/-- For an abelian Lie algebra, symmetrization agrees with the isomorphism `S(L) ≃ₐ U(L)`. -/
theorem pbwSymmetrizationMap_apply_of_isLieAbelian [IsLieAbelian L]
    (p : SymmetricAlgebra R L) :
    pbwSymmetrizationMap R L p = symmetricAlgebraEquiv R L p :=
  LinearMap.congr_fun (pbwSymmetrizationMap_eq_symmetricAlgebraEquiv R L) p

end TauCeti.UniversalEnvelopingAlgebra
