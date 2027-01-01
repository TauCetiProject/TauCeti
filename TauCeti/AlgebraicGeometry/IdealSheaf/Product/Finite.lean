/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent

/-!
# Finiteness of closed subschemes cut out by products of ideal sheaves

A product of ideal sheaves cutting out finite subschemes again cuts out a finite subscheme
when the product subscheme is locally of finite type over the base.
In particular this holds for powers (`TauCeti.isFinite_pow_subschemeι_comp`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- If `V(I)` and `V(J)` are finite over `S`, and `V(I * J)` is locally of finite type over
`S`, then `V(I * J)` is finite over `S`. -/
theorem isFinite_mul_subschemeι_comp {X S : Scheme.{u}} (I J : X.IdealSheafData) {f : X ⟶ S}
    [LocallyOfFiniteType ((I * J).subschemeι ≫ f)]
    [IsFinite (I.subschemeι ≫ f)] [IsFinite (J.subschemeι ≫ f)] :
    IsFinite ((I * J).subschemeι ≫ f) := by
  -- The coproduct `V(I) ⨿ V(J)` gives a finite surjective cover of `V(I * J)` over `S`.
  have hIle : I * J ≤ I := mul_le_of_le_one_right bot_le le_top
  have hJle : I * J ≤ J := mul_le_of_le_one_left bot_le le_top
  let q : I.subscheme ⨿ J.subscheme ⟶ (I * J).subscheme :=
    coprod.desc (inclusion hIle) (inclusion hJle)
  have : IsFinite q := inferInstanceAs (IsFinite (coprod.desc (inclusion hIle) (inclusion hJle)))
  have hqcomp : q ≫ ((I * J).subschemeι ≫ f) =
      coprod.desc (I.subschemeι ≫ f) (J.subschemeι ≫ f) := by
    apply coprod.hom_ext <;> simp [q, inclusion_subschemeι_assoc]
  have : Surjective q := ⟨fun z ↦ by
    have hz : (I * J).subschemeι z ∈ Set.range I.subschemeι ∪ Set.range J.subschemeι := by
      rw [range_subschemeι, range_subschemeι, ← TopologicalSpace.Closeds.coe_sup, ← support_mul,
        ← range_subschemeι]
      exact ⟨z, rfl⟩
    have hlift {W : Scheme.{u}} (ι : W ⟶ I.subscheme ⨿ J.subscheme) (y : W)
        (hy : (ι ≫ q ≫ (I * J).subschemeι) y = (I * J).subschemeι z) : ∃ w, q w = z := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hy
      exact ⟨ι y, (I * J).subschemeι.isEmbedding.injective hy⟩
    rcases hz with ⟨y, hy⟩ | ⟨y, hy⟩
    exacts [hlift coprod.inl y (by simp [q, hy]),
      hlift coprod.inr y (by simp [q, hy])]⟩
  have : IsFinite (q ≫ ((I * J).subschemeι ≫ f)) := hqcomp ▸ inferInstance
  have : IsSeparated ((I * J).subschemeι ≫ f) :=
    .of_comp_surjective q ((I * J).subschemeι ≫ f)
  exact IsFinite.of_surjective_of_isIntegralHom_comp q _

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti

open AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- If each `V(I i)` for `i ∈ s` is finite over `S` and the product subscheme is locally of finite
type over `S`, then the product subscheme is finite over `S`. -/
theorem isFinite_prod_subschemeι_comp {X S : Scheme.{u}} {f : X ⟶ S}
    {ι : Type*} (s : Finset ι) {I : ι → X.IdealSheafData}
    [hft : LocallyOfFiniteType ((∏ i ∈ s, I i).subschemeι ≫ f)]
    (hfin : ∀ i ∈ s, IsFinite ((I i).subschemeι ≫ f)) :
    IsFinite ((∏ i ∈ s, I i).subschemeι ≫ f) := by
  classical
  induction s using Finset.induction_on generalizing hft with
  | empty =>
    rw [Finset.prod_empty, one_eq_top]
    infer_instance
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hft ⊢
    have hle : I a * (∏ i ∈ s, I i) ≤ ∏ i ∈ s, I i := mul_le_of_le_one_left bot_le le_top
    have : LocallyOfFiniteType ((∏ i ∈ s, I i).subschemeι ≫ f) := by
      rw [← inclusion_subschemeι_assoc hle]
      infer_instance
    have := hfin a (Finset.mem_insert_self a s)
    have := ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    exact (I a).isFinite_mul_subschemeι_comp (∏ i ∈ s, I i)

/-- If the closed subscheme of `I` is finite over `S`, then so is that of `I ^ n`, if it is locally
of finite type over `S`. -/
theorem isFinite_pow_subschemeι_comp {X S : Scheme.{u}} {f : X ⟶ S} {I : X.IdealSheafData} (n : ℕ)
    [hft : LocallyOfFiniteType ((I ^ n).subschemeι ≫ f)] (hfin : IsFinite (I.subschemeι ≫ f)) :
    IsFinite ((I ^ n).subschemeι ≫ f) := by
  have h := isFinite_prod_subschemeι_comp (Finset.range n) (I := fun _ ↦ I) (f := f)
    (hft := by rwa [Finset.prod_const, Finset.card_range]) fun _ _ ↦ hfin
  rwa [Finset.prod_const, Finset.card_range] at h

end TauCeti
