/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Basic
public import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.Algebra.Group.Action.Pow

/-!
# Restriction and corestriction for the groups `W_i(F)`

Let `F ⊆ E ⊆ K` be a tower of fields, where `K` is a separable closure of `F`, and hence of `E` when
`E / F` is separable. Both `W_i(F)` and `W_i(E)` are groups of roots of unity of `K`, and
`W_i(F) ⊆ W_i(E)`. This inclusion is the restriction map in degree zero of Galois cohomology. For
`E / F` finite there is also the corestriction `W_i(E) → W_i(F)`, the sum of the translates in the
`i`-th twist over the cosets of `Gal(K/E)` in `Gal(K/F)`. The composite of the two on `W_i(F)` is
multiplication by `[E : F]`.

For a field extension `E / F` with separable closures that are not chosen compatibly, an embedding
`j` of the closure of `F` into the closure of `E` induces a map `W_i(F) → W_i(E)`. It depends on
`j`: automorphisms of the closure of `F` act nontrivially on roots of unity.

## Main definitions

* `TauCeti.WInvariant.res`: the restriction `W_i(F) → W_i(E)`.
* `TauCeti.WInvariant.cor`: the corestriction `W_i(E) → W_i(F)`.
* `TauCeti.WInvariant.map`: the map `W_i(F) → W_i(E)` attached to an embedding of the chosen
  separable closures.

## Main results

* `TauCeti.WInvariant.res_injective`: restriction is injective.
* `TauCeti.WInvariant.cor_comp_res`: `cor ∘ res` is multiplication by `[E : F]`.
* `TauCeti.wInvariant_dvd_wInvariant`: `w_i(F)` divides `w_i(E)`.
* `TauCeti.WInvariant.le_mul_finrank`: `W_i(E) ⊆ W_{i · [E : F]}(F)`.
* `TauCeti.wInvariant_eq_of_algEquiv`: `w_i(F)` does not depend on the separable closure.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, §2.
-/

public section

namespace TauCeti

namespace WInvariant

section Tower

variable (F E K : Type*) [Field F] [Field E] [Field K] [Algebra F E] [Algebra E K] [Algebra F K]
  [IsScalarTower F E K] (i : ℤ)

/-- The invariants of the subgroup `Gal(K/E)` of `Gal(K/F)` on the `i`-th twist are `W_i(E)`. -/
theorem invariants_comp_subtype_embeddingSubgroup :
    Representation.invariants
      ((rootsOfUnityTwist Gal(K/F) K i).comp (embeddingSubgroup F E K).subtype) =
        WInvariant E K i := by
  have h := rootsOfUnityTwist_comp (L := K)
    (AlgEquiv.restrictScalarsHom F : Gal(K/E) →* Gal(K/F)) (fun _ _ ↦ rfl) i
  ext x
  rw [eq_invariants, ← h, ← range_restrictScalarsHom_eq_embeddingSubgroup]
  simp

/-- `W_i(F) ⊆ W_i(E)` for a field extension `E / F` inside `K`. -/
theorem le_of_isScalarTower : WInvariant F K i ≤ WInvariant E K i := by
  rw [← invariants_comp_subtype_embeddingSubgroup F E K i, eq_invariants]
  exact fun x hx σ ↦ hx σ

/-- **Restriction** `W_i(F) → W_i(E)` for a field extension `E / F` inside `K`: the inclusion. -/
noncomputable def res : WInvariant F K i →ₗ[ℤ] WInvariant E K i :=
  Submodule.inclusion (le_of_isScalarTower F E K i)

variable {F K i} in
/-- Restriction does not change the underlying root of unity. -/
@[simp]
theorem coe_res (x : WInvariant F K i) :
    (res F E K i x : Additive (CommGroup.torsion Kˣ)) = x :=
  (rfl)

/-- Restriction is injective. -/
theorem res_injective : Function.Injective (res F E K i) :=
  Submodule.inclusion_injective _

/-- `W_i(E) ⊆ W_{i · [E : F]}(F)` for an extension `E / F` inside a normal extension `K / F`. The
statement is empty when `E / F` is infinite, as then `[E : F] = 0` in `ℕ`. -/
theorem le_mul_finrank [Normal F K] :
    WInvariant E K i ≤ WInvariant F K (i * Module.finrank F E) := by
  refine le_trans (fun x hx ↦ ?_) <| le_of_dvd <|
    mul_dvd_mul_left i (Int.natCast_dvd_natCast.2 (index_embeddingSubgroup_dvd_finrank F E K))
  rw [← invariants_comp_subtype_embeddingSubgroup F E K i, Representation.mem_invariants] at hx
  rw [mem_iff]
  exact zpow_mul_index_smul_eq_self (Units.isOfFinOrder_val.2 x.toMul.property) fun g hg ↦
    rootsOfUnityTwist_apply_eq_self_iff.1 (hx ⟨g, hg⟩)

section Corestriction

variable [FiniteDimensional F E]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **Corestriction** `W_i(E) → W_i(F)` for a finite extension `E / F` inside `K`: the sum
of the translates of `x` in the `i`-th twist over representatives of the cosets of `Gal(K/E)` in
`Gal(K/F)`. -/
noncomputable def cor : WInvariant E K i →ₗ[ℤ] WInvariant F K i :=
  (LinearEquiv.ofEq _ _ (eq_invariants F K i).symm).toLinearMap ∘ₗ
    Representation.relNormInvariants (rootsOfUnityTwist Gal(K/F) K i)
      (embeddingSubgroup F E K) ∘ₗ
    (LinearEquiv.ofEq _ _ (invariants_comp_subtype_embeddingSubgroup F E K i).symm).toLinearMap

variable {E K i} in
/-- The corestriction is the relative norm of the `i`-th twist from `Gal(K/E)` to `Gal(K/F)`. -/
theorem coe_cor (x : WInvariant E K i) :
    (cor F E K i x : Additive (CommGroup.torsion Kˣ)) =
      Representation.relNorm (rootsOfUnityTwist Gal(K/F) K i)
        (embeddingSubgroup F E K) x := by
  simp [cor]

variable {E K i} in
/-- **Corestriction is computed by any family of coset representatives**: if the classes of the
`σ j` are the cosets of `Gal(K/E)` in `Gal(K/F)`, each occurring once, then `cor x` is the sum of
the elements `σ j • x` of the `i`-th twist. -/
theorem coe_cor_eq_sum_of_bijective {ι : Type*} [Fintype ι] (σ : ι → Gal(K/F))
    (hσ : Function.Bijective fun j ↦
      (σ j : Gal(K/F) ⧸ embeddingSubgroup F E K))
    (x : WInvariant E K i) :
    (cor F E K i x : Additive (CommGroup.torsion Kˣ)) =
      ∑ j, rootsOfUnityTwist Gal(K/F) K i (σ j) x := by
  have hx := (Representation.mem_invariants _ _).1 <|
    (invariants_comp_subtype_embeddingSubgroup F E K i).ge x.property
  rw [coe_cor, Representation.relNorm_apply_eq_sum_of_bijective _ σ hσ hx]

variable [Normal F K] [Algebra.IsSeparable F E]

/-- `cor (res x) = [E : F] • x` when `E / F` is separable and `K / F` is normal. -/
@[simp]
theorem cor_res (x : WInvariant F K i) : cor F E K i (res F E K i x) = Module.finrank F E • x := by
  ext1
  rw [coe_cor, coe_res, Representation.relNorm_apply_of_forall_apply_eq _
    (mem_iff_forall_rootsOfUnityTwist_apply.1 x.property),
    index_embeddingSubgroup, Submodule.coe_smul_of_tower]

/-- **`cor ∘ res = [E : F]`** on `W_i(F)`. -/
theorem cor_comp_res :
    (cor F E K i).comp (res F E K i) = (Module.finrank F E : ℤ) • LinearMap.id := by
  ext1 x
  simp

end Corestriction

end Tower

section Map

variable {F E K K' : Type*} [Field F] [Field E] [Field K] [Field K'] [Algebra F K]
  [Algebra F K'] [Algebra E K']

/-- If every automorphism of `K'` over `E` restricts along `j : K → K'` to an automorphism of `K`
over `F`, then `j` maps `W_i(F)` into `W_i(E)`. -/
private theorem torsionMap_mem {j : K →ₐ[F] K'}
    (hj : ∀ σ : Gal(K'/E), ∃ τ : Gal(K/F), ∀ y, j (τ y) = σ (j y)) {i : ℤ}
    {x : Additive (CommGroup.torsion Kˣ)} (hx : x ∈ WInvariant F K i) :
    (Units.map (j : K →* K')).torsionMap.toAdditive x ∈ WInvariant E K' i := by
  rw [mem_iff] at hx ⊢
  intro σ
  obtain ⟨τ, hτ⟩ := hj σ
  have h := apply_zpow_smul (f := j) (a := τ) (b := σ) hτ i ((x.toMul : Kˣ) : K)
  simp only [AlgEquiv.smul_def, hx τ] at h
  simpa using h.symm

/-- The map `W_i(F) → W_i(E)` given by an embedding `j` along which automorphisms restrict. -/
private noncomputable def mapOfRestrict (j : K →ₐ[F] K')
    (hj : ∀ σ : Gal(K'/E), ∃ τ : Gal(K/F), ∀ y, j (τ y) = σ (j y)) (i : ℤ) :
    WInvariant F K i →ₗ[ℤ] WInvariant E K' i :=
  ((Units.map (j : K →* K')).torsionMap.toAdditive.toIntLinearMap ∘ₗ
    (WInvariant F K i).subtype).codRestrict _ fun x ↦ by
      simpa using torsionMap_mem hj x.property

private theorem mapOfRestrict_injective (j : K →ₐ[F] K')
    (hj : ∀ σ : Gal(K'/E), ∃ τ : Gal(K/F), ∀ y, j (τ y) = σ (j y)) (i : ℤ) :
    Function.Injective (mapOfRestrict j hj i) := fun _ _ h ↦
  Subtype.ext <| Additive.toMul.injective <|
    MonoidHom.torsionMap_injective (Units.map_injective j.injective) (congrArg Subtype.val h)

variable [Algebra F E] [IsScalarTower F E K'] [Normal F K]

private theorem exists_forall_apply_eq (j : K →ₐ[F] K') (σ : Gal(K'/E)) :
    ∃ τ : Gal(K/F), ∀ y, j (τ y) = σ (j y) := by
  obtain ⟨τ, hτ⟩ := j.exists_comp_eq_of_normal ((σ.restrictScalars F).toAlgHom.comp j)
  exact ⟨τ, fun y ↦ by simpa using DFunLike.congr_fun hτ y⟩

variable (E) in
/-- The map `W_i(F) → W_i(E)` attached to a field extension `E / F`, a normal extension `K` of `F`
and an extension `K'` of `E`, for instance separable closures, and an embedding `j : K → K'` over
`F`: it applies `j` to roots of unity. It depends on `j`. -/
noncomputable def map (j : K →ₐ[F] K') (i : ℤ) : WInvariant F K i →ₗ[ℤ] WInvariant E K' i :=
  mapOfRestrict j (exists_forall_apply_eq j) i

/-- On roots of unity, `map E j i` is `j`. -/
@[simp]
theorem coe_map (j : K →ₐ[F] K') (x : WInvariant F K i) :
    (((map E j i x : Additive (CommGroup.torsion K'ˣ)).toMul : K'ˣ) : K') =
      j (((x : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) : K) := by
  simp [map, mapOfRestrict]

/-- The map attached to an embedding of separable closures is injective. -/
theorem map_injective (j : K →ₐ[F] K') (i : ℤ) : Function.Injective (map E j i) :=
  mapOfRestrict_injective j (exists_forall_apply_eq j) i

end Map

end WInvariant

/-- **`w_i(F)` divides `w_i(E)`** for a field extension `E / F` inside `K`. The statement is empty
when `W_i(E)` is infinite, as then `w_i(E) = 0`. -/
theorem wInvariant_dvd_wInvariant (F E K : Type*) [Field F] [Field E] [Field K] [Algebra F E]
    [Algebra E K] [Algebra F K] [IsScalarTower F E K] (i : ℤ) :
    wInvariant F K i ∣ wInvariant E K i := by
  rw [wInvariant_def, wInvariant_def]
  exact AddSubgroup.card_dvd_of_injective (WInvariant.res F E K i).toAddMonoidHom
    (WInvariant.res_injective F E K i)

/-- **`w_i(F)` does not depend on the separable closure**: isomorphic extensions `K` and `K'` of `F`
give the same number. -/
theorem wInvariant_eq_of_algEquiv {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K]
    [Algebra F K'] (e : K ≃ₐ[F] K') (i : ℤ) : wInvariant F K i = wInvariant F K' i := by
  -- Conjugation by `e` identifies the automorphisms of `K` over `F` with those of `K'`.
  have h (σ : Gal(K'/F)) : ∃ τ : Gal(K/F), ∀ y, e.toAlgHom (τ y) = σ (e.toAlgHom y) :=
    ⟨(e.trans σ).trans e.symm, by simp⟩
  have h' (σ : Gal(K/F)) : ∃ τ : Gal(K'/F), ∀ y, e.symm.toAlgHom (τ y) = σ (e.symm.toAlgHom y) :=
    ⟨(e.symm.trans σ).trans e, by simp⟩
  rw [wInvariant_def, wInvariant_def]
  exact Nat.dvd_antisymm
    (AddSubgroup.card_dvd_of_injective (WInvariant.mapOfRestrict _ h i).toAddMonoidHom
      (WInvariant.mapOfRestrict_injective _ h i))
    (AddSubgroup.card_dvd_of_injective (WInvariant.mapOfRestrict _ h' i).toAddMonoidHom
      (WInvariant.mapOfRestrict_injective _ h' i))

end TauCeti
