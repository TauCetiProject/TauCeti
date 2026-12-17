/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Engel

/-!
# A normalizer and the opposite filtration

Consider a Lie algebra of nilpotent endomorphisms. Its lower central series on the
representation space gives a finite decreasing filtration. Each element of the Lie
algebra takes a layer into the next layer. A map that normalizes the Lie algebra
preserves every layer. If the difference of that map from the identity lowers the
opposite filtration, the map is the identity.

For a split action with distinct weights on the successive quotients, this is the
linear algebra step that excludes a nontrivial normalizer in the opposite
unipotent group.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §6, Lemma 6.8.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- An endomorphism that preserves one filtration and acts as the identity on
successive quotients of an opposite filtration fixes every vector. -/
theorem LinearMap.eq_id_of_preserves_opposite_filtration
    {F C : ℕ → Submodule K V} {d : ℕ} (h₀ : F 0 = ⊤) (hd : F d = ⊥)
    (hc : ∀ k ≤ d, IsCompl (F k) (C k)) (g : Module.End K V)
    (hg : ∀ k, ∀ v ∈ F k, g v ∈ F k)
    (hu : ∀ k < d, ∀ v ∈ C (k + 1), g v - v ∈ C k) : g = LinearMap.id := by
  have fix (k : ℕ) (hk : k ≤ d) (v : V) (hv : v ∈ C k) : g v = v := by
    induction k generalizing v with
    | zero =>
      have hz := Submodule.disjoint_def.mp (hc 0 hk).disjoint v (by rw [h₀]; trivial) hv
      rw [hz, map_zero]
    | succ k ih =>
      have h := hc k (Nat.le_of_succ_le hk)
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
        (show v ∈ F k ⊔ C k by rw [h.sup_eq_top]; trivial)
      have hf : g (x + y) - (x + y) ∈ F k := by
        rw [map_add, ih (Nat.le_of_succ_le hk) y hy, add_sub_add_right_eq_sub]
        exact (F k).sub_mem (hg k x hx) hx
      exact sub_eq_zero.mp (Submodule.disjoint_def.mp h.disjoint _ hf (hu k hk _ hv))
  have ht := (hc d le_rfl).sup_eq_top
  rw [hd, bot_sup_eq] at ht
  exact LinearMap.ext fun v ↦ fix d le_rfl v (by rw [ht]; trivial)

namespace LieSubalgebra

variable (L : LieSubalgebra K (Module.End K V))

/-- A linear map intertwining the operators in `L` with operators in `L`
preserves each term of the lower central series on `V`. -/
theorem map_mem_lowerCentralSeries (g : Module.End K V)
    (hg : ∀ x ∈ L, ∃ y ∈ L, ∀ v, g (x v) = y (g v)) (k : ℕ) :
    ∀ v ∈ LieModule.lowerCentralSeries K L V k, g v ∈ LieModule.lowerCentralSeries K L V k := by
  induction k with
  | zero =>
    rw [LieModule.lowerCentralSeries_zero]
    exact fun _ _ ↦ LieSubmodule.mem_top _
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ]
    let N := LieModule.lowerCentralSeries K L V k
    let S := (⁅(⊤ : LieIdeal K L), N⁆ : LieSubmodule K L V).toSubmodule
    suffices h : S ≤ S.comap g from fun _ hv ↦ h hv
    unfold S
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨x, -, v, hv, rfl⟩
    obtain ⟨y, hy, he⟩ := hg x.val x.property
    refine Submodule.mem_comap.mpr ?_
    have hm : g (x.val v) = ⁅(⟨y, hy⟩ : L), g v⁆ := he v
    rw [← LieSubmodule.lieIdeal_oper_eq_linear_span']
    rw [show g ⁅x, v⁆ = ⁅(⟨y, hy⟩ : L), g v⁆ from hm]
    exact LieSubmodule.lie_mem_lie
      (show (⟨y, hy⟩ : L) ∈ (⊤ : LieIdeal K L) from trivial) (show g v ∈ N from ih v hv)

/-- Engel's filtration has trivial intersection between its Lie algebra normalizer and
the group of maps that act strictly triangularly relative to a complementary flag.
The depth depends on the Lie algebra alone. -/
theorem exists_depth_eq_id_of_normalizes [IsNoetherian K V]
    (hn : ∀ x ∈ L, IsNilpotent x) :
    ∃ d, LieModule.lowerCentralSeries K L V d = ⊥ ∧
      ∀ C : ℕ → Submodule K V,
      (∀ k ≤ d, IsCompl (LieModule.lowerCentralSeries K L V k).toSubmodule (C k)) →
      ∀ g : Module.End K V, (∀ x ∈ L, ∃ y ∈ L, ∀ v, g (x v) = y (g v)) →
      (∀ k < d, ∀ v ∈ C (k + 1), g v - v ∈ C k) → g = LinearMap.id := by
  have h : LieModule.IsNilpotent L V :=
    (LieModule.isNilpotent_iff_forall' (R := K)).mpr fun x ↦ hn x.val x.property
  obtain ⟨d, hd⟩ := (LieModule.isNilpotent_iff K L V).mp h
  refine ⟨d, hd, fun C hc g hg hu ↦ ?_⟩
  apply LinearMap.eq_id_of_preserves_opposite_filtration _ _ hc g _ hu
  · rw [LieModule.lowerCentralSeries_zero]
    rfl
  · rw [hd]
    rfl
  · exact L.map_mem_lowerCentralSeries g hg

end LieSubalgebra
