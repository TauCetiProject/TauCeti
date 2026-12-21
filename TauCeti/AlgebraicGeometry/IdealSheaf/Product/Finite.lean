/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Finiteness of closed subschemes cut out by products of ideal sheaves

Under a morphism locally of finite type, a product of ideal sheaves cutting out
finite subschemes again cuts out a finite subscheme.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- **The closed subscheme of a product of two finite ideal sheaves is finite.** Let `f : X ⟶ S` be
locally of finite type. If `V(I)` and `V(J)` are finite
over `S`, then `V(I * J)` is finite over `S`. -/
theorem isFinite_mul_subschemeι_comp {X S : Scheme.{u}} (I J : X.IdealSheafData) {f : X ⟶ S}
    [LocallyOfFiniteType f]
    [IsFinite (I.subschemeι ≫ f)] [IsFinite (J.subschemeι ≫ f)] :
    IsFinite ((I * J).subschemeι ≫ f) := by
  -- The coproduct `V(I) ⨿ V(J)` surjects onto `V(I * J)` over `S`, transferring universal
  -- closedness, separatedness and finiteness of fibres.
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
  have : UniversallyClosed ((I * J).subschemeι ≫ f) :=
    .of_comp_surjective q ((I * J).subschemeι ≫ f)
  have : IsSeparated ((I * J).subschemeι ≫ f) :=
    .of_comp_surjective q ((I * J).subschemeι ≫ f)
  have : IsProper ((I * J).subschemeι ≫ f) := ⟨⟩
  have : LocallyQuasiFinite ((I * J).subschemeι ≫ f) :=
    .of_finite_preimage_singleton _ fun s ↦
      (((q ≫ ((I * J).subschemeι ≫ f)).finite_preimage_singleton s).image q).subset fun z hz ↦ by
        obtain ⟨w, rfl⟩ := q.surjective z
        exact ⟨w, hz, rfl⟩
  exact .of_isProper_of_locallyQuasiFinite _

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti

open AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- **The closed subscheme of a finite product of finite ideal sheaves is finite.** Let `f : X ⟶ S`
be locally of finite type. If `V(I i)` is finite
over `S` for each `i ∈ s`, then `V(∏ i ∈ s, I i)` is finite over `S`. -/
theorem isFinite_prod_subschemeι_comp {X S : Scheme.{u}} {f : X ⟶ S}
    [LocallyOfFiniteType f] {ι : Type*} (s : Finset ι)
    {I : ι → X.IdealSheafData} (hfin : ∀ i ∈ s, IsFinite ((I i).subschemeι ≫ f)) :
    IsFinite ((∏ i ∈ s, I i).subschemeι ≫ f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_eq_top]
    infer_instance
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have := hfin a (Finset.mem_insert_self a s)
    have := ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    exact (I a).isFinite_mul_subschemeι_comp (∏ i ∈ s, I i)

end TauCeti
