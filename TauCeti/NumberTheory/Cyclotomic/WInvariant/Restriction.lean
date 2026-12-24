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
`j`: automorphisms of the closure of `F` act nontrivially on roots of unity. An isomorphism between
two separable closures of `F` induces in the same way an isomorphism between the two groups
`W_i(F)`.

## Main definitions

* `TauCeti.WInvariant.res`: the restriction `W_i(F) → W_i(E)`.
* `TauCeti.WInvariant.cor`: the corestriction `W_i(E) → W_i(F)`.
* `TauCeti.WInvariant.map`: the map `W_i(F) → W_i(E)` attached to an embedding of the chosen
  separable closures.
* `TauCeti.WInvariant.congr`: the isomorphism between the groups `W_i(F)` for two separable closures
  attached to an isomorphism of the closures.

## Main results

* `TauCeti.WInvariant.res_injective`: restriction is injective.
* `TauCeti.WInvariant.cor_res_eq_finSepDegree_nsmul`, `TauCeti.WInvariant.cor_comp_res`: `cor ∘ res`
  is multiplication by the separable degree of `E / F`, which is `[E : F]` for separable `E / F`.
* `TauCeti.WInvariant.map_id`, `TauCeti.WInvariant.map_comp`: functoriality of `map`.
* `TauCeti.WInvariant.map_id_eq_res`: for one closure `K` of both fields, `map` is restriction.
* `TauCeti.wInvariant_dvd_wInvariant`: `w_i(F)` divides `w_i(E)`.
* `TauCeti.WInvariant.le_mul_finSepDegree`, `TauCeti.WInvariant.le_mul_finrank`: `W_i(E)` lies in
  `W_{i · d}(F)` for `d` the separable degree of `E / F`, and for `d = [E : F]`.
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

/-- `W_i(E) ⊆ W_{i · d}(F)` for an extension `E / F` of separable degree `d` inside a normal
extension `K / F`. The statement is empty when `E` has infinitely many embeddings into `K` over
`F`, as then `d = 0` in `ℕ`. -/
theorem le_mul_finSepDegree [Normal F K] :
    WInvariant E K i ≤ WInvariant F K (i * Field.finSepDegree F E) := by
  intro x hx
  rw [← invariants_comp_subtype_embeddingSubgroup F E K i, Representation.mem_invariants] at hx
  rw [mem_iff, ← index_embeddingSubgroup_eq_finSepDegree F E K]
  exact zpow_mul_index_smul_eq_self (Units.isOfFinOrder_val.2 x.toMul.property) fun g hg ↦
    rootsOfUnityTwist_apply_eq_self_iff.1 (hx ⟨g, hg⟩)

/-- `W_i(E) ⊆ W_{i · [E : F]}(F)` for an extension `E / F` inside a normal extension `K / F`. The
statement is empty when `E / F` is infinite, as then `[E : F] = 0` in `ℕ`. -/
theorem le_mul_finrank [Normal F K] :
    WInvariant E K i ≤ WInvariant F K (i * Module.finrank F E) :=
  (le_mul_finSepDegree F E K i).trans <| le_of_dvd <|
    mul_dvd_mul_left i (Int.natCast_dvd_natCast.2 (Field.finSepDegree_dvd_finrank F E))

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

variable [Normal F K]

/-- `cor (res x) = d • x` when `E / F` has separable degree `d` and `K / F` is normal. -/
theorem cor_res_eq_finSepDegree_nsmul (x : WInvariant F K i) :
    cor F E K i (res F E K i x) = Field.finSepDegree F E • x := by
  ext1
  rw [coe_cor, coe_res, Representation.relNorm_apply_of_forall_apply_eq _
    (mem_iff_forall_rootsOfUnityTwist_apply.1 x.property),
    index_embeddingSubgroup_eq_finSepDegree, Submodule.coe_smul_of_tower]

variable [Algebra.IsSeparable F E]

/-- `cor (res x) = [E : F] • x` when `E / F` is separable and `K / F` is normal. -/
@[simp]
theorem cor_res (x : WInvariant F K i) : cor F E K i (res F E K i x) = Module.finrank F E • x := by
  rw [cor_res_eq_finSepDegree_nsmul, Field.finSepDegree_eq_finrank_of_isSeparable]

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

private theorem coe_mapOfRestrict (j : K →ₐ[F] K')
    (hj : ∀ σ : Gal(K'/E), ∃ τ : Gal(K/F), ∀ y, j (τ y) = σ (j y)) (i : ℤ) (x : WInvariant F K i) :
    (((mapOfRestrict j hj i x : Additive (CommGroup.torsion K'ˣ)).toMul : K'ˣ) : K') =
      j (((x : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) : K) := by
  simp [mapOfRestrict]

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
      j (((x : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) : K) :=
  coe_mapOfRestrict j (exists_forall_apply_eq j) i x

/-- The map attached to an embedding of separable closures is injective. -/
theorem map_injective (j : K →ₐ[F] K') (i : ℤ) : Function.Injective (map E j i) :=
  mapOfRestrict_injective j (exists_forall_apply_eq j) i

/-- The maps attached to embeddings `j : K → K'` over `F` and `j' : K' → K''` over `E` compose to
the map attached to `j' ∘ j`. -/
theorem map_comp {E' K'' : Type*} [Field E'] [Field K''] [Algebra E E'] [Algebra F E']
    [Algebra E' K''] [Algebra E K''] [Algebra F K''] [IsScalarTower E E' K'']
    [IsScalarTower F E' K''] [IsScalarTower F E K''] [Normal E K'] (j' : K' →ₐ[E] K'')
    (j : K →ₐ[F] K') (i : ℤ) :
    map E' ((j'.restrictScalars F).comp j) i = (map E' j' i).comp (map E j i) := by
  ext x
  simp

end Map

/-- For a field extension `E / F` inside a normal extension `K / F`, the map `W_i(F) → W_i(E)`
attached to the identity of `K` is restriction. -/
theorem map_id_eq_res (F E K : Type*) [Field F] [Field E] [Field K] [Algebra F E] [Algebra E K]
    [Algebra F K] [IsScalarTower F E K] [Normal F K] (i : ℤ) :
    map E (AlgHom.id F K) i = res F E K i := by
  ext x
  simp

/-- The map attached to the identity of `K` and the trivial extension `F / F` is the identity. -/
@[simp]
theorem map_id (F K : Type*) [Field F] [Field K] [Algebra F K] [Normal F K] (i : ℤ) :
    map F (AlgHom.id F K) i = LinearMap.id := by
  ext x
  simp

section Congr

variable {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']

/-- Conjugation by an isomorphism `e : K ≃ K'` over `F` identifies the automorphisms of `K'` over
`F` with those of `K`. -/
private theorem exists_forall_algEquiv_apply_eq (e : K ≃ₐ[F] K') (σ : Gal(K'/F)) :
    ∃ τ : Gal(K/F), ∀ y, e.toAlgHom (τ y) = σ (e.toAlgHom y) :=
  ⟨(e.trans σ).trans e.symm, by simp⟩

/-- **The groups `W_i(F)` for two separable closures are isomorphic**: the isomorphism attached to
an isomorphism `e : K ≃ K'` of extensions of `F` applies `e` to roots of unity. It depends on
`e`. -/
noncomputable def congr (e : K ≃ₐ[F] K') (i : ℤ) : WInvariant F K i ≃ₗ[ℤ] WInvariant F K' i :=
  .ofLinearMap (mapOfRestrict e.toAlgHom (exists_forall_algEquiv_apply_eq e) i)
    (mapOfRestrict e.symm.toAlgHom (exists_forall_algEquiv_apply_eq e.symm) i)
    (by ext x; simp [coe_mapOfRestrict]) (by ext x; simp [coe_mapOfRestrict])

/-- On roots of unity, `congr e i` is `e`. -/
@[simp]
theorem coe_congr (e : K ≃ₐ[F] K') (i : ℤ) (x : WInvariant F K i) :
    (((congr e i x : Additive (CommGroup.torsion K'ˣ)).toMul : K'ˣ) : K') =
      e (((x : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) : K) := by
  simp [congr, coe_mapOfRestrict]

/-- The inverse of the isomorphism attached to `e` is the one attached to `e.symm`. -/
@[simp]
theorem congr_symm (e : K ≃ₐ[F] K') (i : ℤ) : (congr e i).symm = congr e.symm i :=
  (rfl)

/-- The identity of `K` induces the identity. -/
@[simp]
theorem congr_refl (i : ℤ) :
    congr (AlgEquiv.refl : K ≃ₐ[F] K) i = LinearEquiv.refl ℤ (WInvariant F K i) := by
  ext x
  simp

/-- A composite of isomorphisms induces the composite of the induced isomorphisms. -/
theorem congr_trans {K'' : Type*} [Field K''] [Algebra F K''] (e : K ≃ₐ[F] K') (e' : K' ≃ₐ[F] K'')
    (i : ℤ) : congr (e.trans e') i = (congr e i).trans (congr e' i) := by
  ext x
  simp

/-- For `K / F` normal, `congr e i` is the map attached to `e` as an embedding. -/
theorem toLinearMap_congr [Normal F K] (e : K ≃ₐ[F] K') (i : ℤ) :
    (congr e i).toLinearMap = map F e.toAlgHom i := by
  ext x
  simp

end Congr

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
  rw [wInvariant_def, wInvariant_def, Nat.card_congr (WInvariant.congr e i).toEquiv]

end TauCeti
