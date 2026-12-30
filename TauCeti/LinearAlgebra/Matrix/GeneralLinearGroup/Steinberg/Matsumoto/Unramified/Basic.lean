/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.TameSymbol

/-!
# The unramified subgroup of `K₂` of a field

Let `(v_i)_{i ∈ ι}` be a family of `ℤᵐ⁰`-valued valuations on a field `F`, with residue fields
`k_i`. A class `x ∈ K₂(F)` is **unramified** at `v_i` if its tame symbol `∂_i x ∈ k_iˣ`
(`Valuation.algebraicK2TameSymbolHom`) is trivial. The classes that are unramified at every member
form the **unramified subgroup** of `K₂(F)`, also called its tame kernel, and those that are
unramified at every member outside a set `S` form the subgroup **unramified outside `S`**.

When the `v_i` are surjective, `x` is unramified at `v_i` exactly when it comes from `K₂` of the
valuation ring of `v_i` (`Valuation.ker_algebraicK2TameSymbolHom`), so the unramified subgroup is
the intersection of the images of these groups. This description shows that unramified classes stay
unramified under an extension of fields that carries integral elements to integral elements.

If the family has finite character, that is, if every `f ∈ Fˣ` has nonzero order at only finitely
many members, then every class of `K₂(F)` is unramified outside a finite set. So the tame symbols
make up one homomorphism `K₂(F) → ⨁ i, k_iˣ`, and its kernel is the unramified subgroup. The primes
of a Dedekind domain and the places of a function field are such families.

## Main definitions

* `TauCeti.AlgebraicK2.unramifiedSubgroup v`: the classes with trivial tame symbol at every `v i`.
* `TauCeti.AlgebraicK2.unramifiedOutside v S`: the classes with trivial tame symbol at `v i` for
  every `i ∉ S`.
* `TauCeti.AlgebraicK2.totalTameSymbolHom v hfin`: the homomorphism `x ↦ (∂_i x)_i` to the direct
  sum, for a family of finite character.

## Main results

* `TauCeti.AlgebraicK2.steinbergSymbol_mem_unramifiedSubgroup`: the Steinberg symbol of two
  elements that are units at every member is unramified.
* `TauCeti.AlgebraicK2.map_mem_unramifiedSubgroup_of_forall_le_one`: so is the image of `K₂(R)`,
  for a ring homomorphism `R → F` with integral values at every member.
* `TauCeti.AlgebraicK2.unramifiedSubgroup_eq_iInf_range`: for surjective valuations, the
  unramified subgroup is the intersection of the images of `K₂` of the valuation rings.
* `TauCeti.AlgebraicK2.map_mem_unramifiedOutside`, `TauCeti.AlgebraicK2.map_mem_unramifiedSubgroup`:
  restriction along a homomorphism of fields `F → E` preserves unramified classes, if each valuation
  on `E` at which this is claimed is integral on the image of `F`, or there is a surjective member
  of the family on `F` whose integral elements go to integral elements. For the classes unramified
  outside `S` that member must lie outside `S`.
* `TauCeti.AlgebraicK2.ker_totalTameSymbolHom`: the kernel of the total tame symbol is the
  unramified subgroup.
* `TauCeti.AlgebraicK2.exists_finite_mem_unramifiedOutside`: for a family of finite character,
  every class is unramified outside a finite set.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Lemma 6.3, p. 234, and Localization Theorem 6.5, p. 236.
-/

public section

noncomputable section

open scoped DirectSum WithZero

namespace TauCeti.AlgebraicK2

variable {F ι κ : Type*} [Field F] (v : ι → Valuation F ℤᵐ⁰)

/-! ### Classes unramified at every member -/

/-- The **unramified subgroup** of `K₂(F)` for a family of valuations `v` on `F`: the classes whose
tame symbol at every `v i` is trivial. -/
def unramifiedSubgroup : Subgroup (AlgebraicK2 F) :=
  ⨅ i, (v i).algebraicK2TameSymbolHom.ker

/-- The unramified subgroup is the intersection of the kernels of the tame symbols. -/
theorem unramifiedSubgroup_def :
    unramifiedSubgroup v = ⨅ i, (v i).algebraicK2TameSymbolHom.ker :=
  (rfl)

variable {v} in
/-- A class is unramified exactly when all its tame symbols are trivial. -/
@[simp]
theorem mem_unramifiedSubgroup_iff {x : AlgebraicK2 F} :
    x ∈ unramifiedSubgroup v ↔ ∀ i, (v i).algebraicK2TameSymbolHom x = 1 := by
  simp [unramifiedSubgroup_def, Subgroup.mem_iInf]

/-- For the empty family every class is unramified. -/
@[simp]
theorem unramifiedSubgroup_of_isEmpty [IsEmpty ι] : unramifiedSubgroup v = ⊤ := by
  rw [unramifiedSubgroup_def, iInf_of_empty]

/-- A class that is unramified for a family is unramified for every family of its members. -/
theorem unramifiedSubgroup_le_comp (f : κ → ι) :
    unramifiedSubgroup v ≤ unramifiedSubgroup (v ∘ f) := fun _ hx ↦
  mem_unramifiedSubgroup_iff.2 fun j ↦ mem_unramifiedSubgroup_iff.1 hx (f j)

/-- Reindexing a family along a surjective map does not change its unramified subgroup. -/
theorem unramifiedSubgroup_comp_of_surjective {f : κ → ι} (hf : Function.Surjective f) :
    unramifiedSubgroup (v ∘ f) = unramifiedSubgroup v := by
  rw [unramifiedSubgroup_def, unramifiedSubgroup_def]
  exact hf.iInf_comp fun i ↦ (v i).algebraicK2TameSymbolHom.ker

variable {v} in
/-- The Steinberg symbol of two elements that are units at every member of the family is
unramified. -/
theorem steinbergSymbol_mem_unramifiedSubgroup {f g : Fˣ}
    (hf : ∀ i, f ∈ (v i).valuationSubring.unitGroup)
    (hg : ∀ i, g ∈ (v i).valuationSubring.unitGroup) (h : Commute f g) :
    steinbergSymbol f g h ∈ unramifiedSubgroup v :=
  mem_unramifiedSubgroup_iff.2 fun i ↦
    (v i).algebraicK2TameSymbolHom_steinbergSymbol_coe_coe ⟨f, hf i⟩ ⟨g, hg i⟩ h

variable {v} in
/-- If a ring homomorphism `f : R → F` takes integral values at every member of the family, then the
image of `K₂(R) → K₂(F)` is unramified. -/
theorem map_mem_unramifiedSubgroup_of_forall_le_one {R : Type*} [Ring R] {f : R →+* F}
    (hf : ∀ i r, v i (f r) ≤ 1) (x : AlgebraicK2 R) : map f x ∈ unramifiedSubgroup v :=
  mem_unramifiedSubgroup_iff.2 fun i ↦
    (v i).algebraicK2TameSymbolHom_map_of_forall_le_one f (hf i) x

variable {v} in
/-- **The unramified subgroup as an intersection of images**: for a family of surjective valuations,
a class is unramified exactly when it comes from `K₂` of the valuation ring of every member. -/
theorem unramifiedSubgroup_eq_iInf_range (hv : ∀ i, Function.Surjective (v i)) :
    unramifiedSubgroup v = ⨅ i, (map (v i).valuationSubring.subtype).range := by
  rw [unramifiedSubgroup_def]
  exact iInf_congr fun i ↦ (v i).ker_algebraicK2TameSymbolHom (hv i)

/-! ### Classes unramified outside a set -/

/-- The subgroup of `K₂(F)` of the classes **unramified outside `S`**, for a family of valuations
`v` on `F` and a set `S` of indices: those whose tame symbol at `v i` is trivial for all `i ∉ S`. -/
def unramifiedOutside (S : Set ι) : Subgroup (AlgebraicK2 F) :=
  unramifiedSubgroup fun i : ↥Sᶜ ↦ v i

/-- The classes unramified outside `S` are the unramified classes of the family of the `v i` with
`i ∉ S`. -/
theorem unramifiedOutside_def (S : Set ι) :
    unramifiedOutside v S = unramifiedSubgroup fun i : ↥Sᶜ ↦ v i :=
  (rfl)

variable {v} {S T : Set ι}

/-- A class is unramified outside `S` exactly when its tame symbols at the members outside `S` are
trivial. -/
@[simp]
theorem mem_unramifiedOutside_iff {x : AlgebraicK2 F} :
    x ∈ unramifiedOutside v S ↔ ∀ i ∉ S, (v i).algebraicK2TameSymbolHom x = 1 := by
  simp [unramifiedOutside_def]

variable (v) in
/-- The classes unramified outside the empty set are the unramified classes. -/
@[simp]
theorem unramifiedOutside_empty : unramifiedOutside v ∅ = unramifiedSubgroup v := by
  ext
  simp

variable (v) in
/-- Every class is unramified outside the set of all indices. -/
@[simp]
theorem unramifiedOutside_univ : unramifiedOutside v Set.univ = ⊤ := by
  ext
  simp

variable (v) in
/-- The subgroup of the classes unramified outside `S` grows with `S`. -/
@[gcongr]
theorem unramifiedOutside_mono (h : S ⊆ T) : unramifiedOutside v S ≤ unramifiedOutside v T :=
  fun _ hx ↦ mem_unramifiedOutside_iff.2 fun i hi ↦
    mem_unramifiedOutside_iff.1 hx i fun hS ↦ hi (h hS)

variable (v S) in
/-- Unramified classes are unramified outside every set. -/
theorem unramifiedSubgroup_le_unramifiedOutside :
    unramifiedSubgroup v ≤ unramifiedOutside v S :=
  unramifiedOutside_empty v ▸ unramifiedOutside_mono v (Set.empty_subset S)

variable (v S T) in
/-- A class is unramified outside `S ∩ T` exactly when it is so outside `S` and outside `T`. -/
theorem unramifiedOutside_inter :
    unramifiedOutside v (S ∩ T) = unramifiedOutside v S ⊓ unramifiedOutside v T := by
  ext x
  simp only [mem_unramifiedOutside_iff, Subgroup.mem_inf, Set.mem_inter_iff, not_and_or, or_imp,
    forall_and]

/-- The Steinberg symbol of two elements that are units at the members outside `S` is unramified
outside `S`. -/
theorem steinbergSymbol_mem_unramifiedOutside {f g : Fˣ}
    (hf : ∀ i ∉ S, f ∈ (v i).valuationSubring.unitGroup)
    (hg : ∀ i ∉ S, g ∈ (v i).valuationSubring.unitGroup) (h : Commute f g) :
    steinbergSymbol f g h ∈ unramifiedOutside v S := by
  rw [unramifiedOutside_def]
  exact steinbergSymbol_mem_unramifiedSubgroup (fun i : ↥Sᶜ ↦ hf i i.property)
    (fun i ↦ hg i i.property) h

/-- If a ring homomorphism `f : R → F` takes integral values at the members outside `S`, then the
image of `K₂(R) → K₂(F)` is unramified outside `S`. -/
theorem map_mem_unramifiedOutside_of_forall_le_one {R : Type*} [Ring R] {f : R →+* F}
    (hf : ∀ i ∉ S, ∀ r, v i (f r) ≤ 1) (x : AlgebraicK2 R) : map f x ∈ unramifiedOutside v S := by
  rw [unramifiedOutside_def]
  exact map_mem_unramifiedSubgroup_of_forall_le_one (fun i : ↥Sᶜ ↦ hf i i.property) x

/-! ### Restriction along a homomorphism of fields -/

section Restriction

variable {E : Type*} [Field E] {w : κ → Valuation E ℤᵐ⁰} {f : F →+* E}

/-- **Restriction preserves the classes unramified outside a set.** Let `f : F → E` be a
homomorphism of fields and `w` a family of valuations on `E`. Suppose that for each `w j` with
`j ∉ T` either all values of `f` are integral, or there is a surjective member `v i` with `i ∉ S`
whose integral elements `f` carries to integral elements of `w j`. Then `K₂(F) → K₂(E)` carries the
classes unramified outside `S` to classes unramified outside `T`. -/
theorem map_mem_unramifiedOutside {T : Set κ}
    (h : ∀ j ∉ T, (∀ r, w j (f r) ≤ 1) ∨
      ∃ i ∉ S, Function.Surjective (v i) ∧ ∀ r, v i r ≤ 1 → w j (f r) ≤ 1)
    {x : AlgebraicK2 F} (hx : x ∈ unramifiedOutside v S) : map f x ∈ unramifiedOutside w T := by
  refine mem_unramifiedOutside_iff.2 fun j hj ↦ ?_
  obtain hf | ⟨i, hiS, hi, hij⟩ := h j hj
  · exact (w j).algebraicK2TameSymbolHom_map_of_forall_le_one f hf x
  · exact (v i).algebraicK2TameSymbolHom_map_eq_one (w j) hi hij
      (mem_unramifiedOutside_iff.1 hx i hiS)

/-- **Restriction preserves unramified classes.** Let `f : F → E` be a homomorphism of fields and
`w` a family of valuations on `E`. Suppose that for each `w j` either all values of `f` are
integral, or there is a surjective member `v i` whose integral elements `f` carries to integral
elements of `w j`. Then `K₂(F) → K₂(E)` carries unramified classes to unramified classes. -/
theorem map_mem_unramifiedSubgroup
    (h : ∀ j, (∀ r, w j (f r) ≤ 1) ∨
      ∃ i, Function.Surjective (v i) ∧ ∀ r, v i r ≤ 1 → w j (f r) ≤ 1)
    {x : AlgebraicK2 F} (hx : x ∈ unramifiedSubgroup v) : map f x ∈ unramifiedSubgroup w := by
  rw [← unramifiedOutside_empty] at hx ⊢
  exact map_mem_unramifiedOutside (by simpa using h) hx

end Restriction

/-! ### Families of finite character -/

section FiniteCharacter

variable (v) (hfin : ∀ f : Fˣ, {i | (v i).ord (f : F) ≠ 0}.Finite)

/-- The **total tame symbol** `K₂(F) → ⨁ i, k_iˣ` of a family of valuations of finite character: the
homomorphism whose `i`-th coordinate is the tame symbol at `v i`
(`TauCeti.AlgebraicK2.totalTameSymbolHom_apply`). It corresponds to
`TauCeti.SymbolGroup.totalTameSymbolHom` under Matsumoto's theorem. -/
def totalTameSymbolHom :
    Additive (AlgebraicK2 F) →+
      ⨁ i, Additive (IsLocalRing.ResidueField (v i).valuationSubring)ˣ :=
  (SymbolGroup.totalTameSymbolHom v hfin).comp (SymbolGroup.equivAlgebraicK2 F).symm.toAddMonoidHom

/-- Matsumoto's isomorphism carries the total tame symbol of the symbol group to that of `K₂`. -/
@[simp]
theorem totalTameSymbolHom_equivAlgebraicK2 (x : SymbolGroup F) :
    totalTameSymbolHom v hfin (SymbolGroup.equivAlgebraicK2 F x) =
      SymbolGroup.totalTameSymbolHom v hfin x := by
  simp [totalTameSymbolHom]

/-- The `i`-th coordinate of the total tame symbol is the tame symbol at `v i`. -/
@[simp]
theorem totalTameSymbolHom_apply (x : Additive (AlgebraicK2 F)) (i : ι) :
    totalTameSymbolHom v hfin x i = .ofMul ((v i).algebraicK2TameSymbolHom x.toMul) := by
  obtain ⟨y, rfl⟩ := (SymbolGroup.equivAlgebraicK2 F).surjective x
  rw [totalTameSymbolHom_equivAlgebraicK2, SymbolGroup.totalTameSymbolHom_apply,
    Valuation.algebraicK2TameSymbolHom_equivAlgebraicK2, ofMul_toMul]

/-- The total tame symbol of a class is trivial exactly when the class is unramified. -/
theorem totalTameSymbolHom_eq_zero_iff {x : Additive (AlgebraicK2 F)} :
    totalTameSymbolHom v hfin x = 0 ↔ x.toMul ∈ unramifiedSubgroup v := by
  simp [DirectSum.ext_iff]

/-- **The kernel of the total tame symbol is the unramified subgroup.** -/
theorem ker_totalTameSymbolHom :
    (totalTameSymbolHom v hfin).ker = (unramifiedSubgroup v).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, totalTameSymbolHom_eq_zero_iff, Additive.mem_toAddSubgroup]

include hfin in
/-- **Finite support of the tame symbols.** For a family of valuations of finite character, every
class of `K₂(F)` has nontrivial tame symbol at only finitely many members. -/
theorem finite_setOf_algebraicK2TameSymbolHom_ne_one (x : AlgebraicK2 F) :
    {i | (v i).algebraicK2TameSymbolHom x ≠ 1}.Finite := by
  refine (SymbolGroup.finite_setOf_tameSymbolHom_ne_zero v hfin
    ((SymbolGroup.equivAlgebraicK2 F).symm (.ofMul x))).subset fun i hi ↦ ?_
  rw [Set.mem_ofPred_eq, ← toMul_eq_one.ne,
    ← (v i).algebraicK2TameSymbolHom_equivAlgebraicK2, AddEquiv.apply_symm_apply]
  exact hi

include hfin in
/-- For a family of valuations of finite character, every class of `K₂(F)` is unramified outside a
finite set. -/
theorem exists_finite_mem_unramifiedOutside (x : AlgebraicK2 F) :
    ∃ S : Set ι, S.Finite ∧ x ∈ unramifiedOutside v S :=
  ⟨_, finite_setOf_algebraicK2TameSymbolHom_ne_one v hfin x,
    mem_unramifiedOutside_iff.2 fun _ hi ↦ not_not.1 hi⟩

end FiniteCharacter

end TauCeti.AlgebraicK2
