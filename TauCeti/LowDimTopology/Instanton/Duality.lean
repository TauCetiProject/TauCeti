/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.UniversalCoefficient.Dual
public import TauCeti.LowDimTopology.Instanton.ReducedHomology

/-!
# Frøyshov's cohomological reducible maps and their dual

Frøyshov writes the instanton complex of an integral homology sphere as a `ZMod 8`-graded cochain
complex `CF` with `d : CFⁱ → CFⁱ⁺¹`. His reducible maps are

`δ_F : CF⁴ → R`,  `δ'_F ∈ CF¹`,  `v_F : CFⁱ → CFⁱ⁺⁴`,

subject to `δ_F d = 0`, `d δ'_F = 0` and `d v_F - v_F d + 2 δ_F ⊗ δ'_F = 0`, where
`δ_F ⊗ δ'_F` is the map `x ↦ δ_F(x) δ'_F` (`TauCeti.Instanton.CochainReducibleMaps`).

The homological package `TauCeti.Instanton.ReducibleMaps` lives on the dual chain complex
`Cᵢ = (CFⁱ)^∨` (`HomologicalComplex.dual`), whose differential `∂` is the transpose of `d`.
Transposing reverses composition, so it turns the commutator `d v_F - v_F d` into `ν ∂ - ∂ ν` for
`ν = v_F^∨`, and the extra term into `2 (δ_F)^∨ (δ'_F)^∨`. The adapter
`TauCeti.Instanton.CochainReducibleMaps.dual` therefore takes

`ν = v_F^∨`,  `δ = (δ'_F)^∨`, the evaluation `f ↦ f(δ'_F)`,  `δ'(1) = -δ_F`,

and the sign of `δ'` is forced: with `δ'(1) = +δ_F` the relation would read
`∂ ν - ν ∂ - 2 δ' δ = 0`. The iterates correspond as
`δ νᵏ = evaluation at v_Fᵏ δ'_F` and `νᵏ δ'(1) = -δ_F v_Fᵏ`
(`TauCeti.Instanton.CochainReducibleMaps.dual_δIter`,
`TauCeti.Instanton.CochainReducibleMaps.dual_δ'Iter`). So, of the data defining the reduced
homology of the dual package, the maps `δⱼ` are the transposes of the iterates `v_Fᵏ δ'_F`, and
the classes `δ'ⱼ` are the negatives of the transposes of the iterates `δ_F v_Fᵏ`.

The cochain complex and its maps are dualized before homology is taken. The homology of the dual
complex is not the dual of the cohomology of `CF` over `ℤ`: by the universal coefficient sequence
of the dual complex (`TauCeti.Algebra.Homology.UniversalCoefficient.Dual`),

`0 ⟶ Ext¹(Hⁱ⁺¹(CF), R) ⟶ Hᵢ(CF^∨) ⟶ Hom(Hⁱ(CF), R) ⟶ 0`

is exact when the cocycles of `CF` are projective and split off, as they are for a complex of free
abelian groups, and the second map `HomologicalComplex.dualKronecker` restricts a cycle of
`CF^∨`, a linear form on `CFⁱ`, to the cocycles. The elements `v_Fᵏ δ'_F` are cocycles and the forms
`δ_F v_Fᵏ` vanish on coboundaries, so they define classes `[v_Fᵏ δ'_F]` in `Hⁱ(CF)`
(`TauCeti.Instanton.CochainReducibleMaps.homologyδ'`) and forms on `Hⁱ(CF)`
(`TauCeti.Instanton.CochainReducibleMaps.homologyδ`), which pair to zero
(`TauCeti.Instanton.CochainReducibleMaps.homologyδ_homologyδ'`). Across the Kronecker map the
invariants of the dual package are read off from them:

* `δⱼ x` is the form induced by `x` evaluated at `[v_Fʲ δ'_F]`
  (`TauCeti.Instanton.CochainReducibleMaps.dual_homologyδ_apply`), so a class lies in `Z(I)`
  exactly when its form kills every `[v_Fʲ δ'_F]`, and the `Ext` term, the kernel of the
  Kronecker map, lies in `Z(I)`;
* `δ'ⱼ` induces the form `-δ_F v_Fʲ`
  (`TauCeti.Instanton.CochainReducibleMaps.dualKronecker_dual_homologyδ'`), so the Kronecker map
  carries `B(I)` onto the span of the forms `δ_F v_Fʲ`.

## Main definitions and results

* `TauCeti.Instanton.CochainReducibleMaps`: Frøyshov's maps `δ_F`, `δ'_F` and `v_F` with their
  relations.
* `TauCeti.Instanton.CochainReducibleMaps.δIter`, `TauCeti.Instanton.CochainReducibleMaps.δ'Iter`:
  the iterates `δ_F v_Fᵏ` and `v_Fᵏ δ'_F`, with `TauCeti.Instanton.CochainReducibleMaps.δIter_d`
  and `TauCeti.Instanton.CochainReducibleMaps.d_δ'Iter`.
* `TauCeti.Instanton.CochainReducibleMaps.reflect`: the reducible maps on the chain complex with
  `CF⁵⁻ⁱ` in degree `i`, with iterates `TauCeti.Instanton.CochainReducibleMaps.reflect_δIter` and
  `TauCeti.Instanton.CochainReducibleMaps.reflect_δ'Iter`, from which the lemmas on the iterates
  of `CF` are deduced.
* `TauCeti.Instanton.CochainReducibleMaps.homologyδ`,
  `TauCeti.Instanton.CochainReducibleMaps.homologyδ'`: the forms `δ_F v_Fᵏ` on cohomology and
  the classes `[v_Fᵏ δ'_F]`, with `TauCeti.Instanton.CochainReducibleMaps.homologyδ_homologyδ'`
  and their degree supports `TauCeti.Instanton.CochainReducibleMaps.homologyδ_eq_zero` and
  `TauCeti.Instanton.CochainReducibleMaps.homologyδ'_eq_zero`.
* `TauCeti.Instanton.CochainReducibleMaps.dual`: the reducible maps on the dual chain complex.
* `TauCeti.Instanton.CochainReducibleMaps.dual_δIter`,
  `TauCeti.Instanton.CochainReducibleMaps.dual_δ'Iter`: the iterates of the dual package.
* `TauCeti.Instanton.CochainReducibleMaps.dual_homologyδ_apply`,
  `TauCeti.Instanton.CochainReducibleMaps.dualKronecker_dual_homologyδ'`: the maps `δⱼ` and the
  classes `δ'ⱼ` of the dual package across the Kronecker map.
* `TauCeti.Instanton.CochainReducibleMaps.mem_dual_reducedCycles_iff`,
  `TauCeti.Instanton.CochainReducibleMaps.range_extToDualHomology_le_dual_reducedCycles`,
  `TauCeti.Instanton.CochainReducibleMaps.map_dualKronecker_dual_reducedBoundaries`: `Z(I)` and
  `B(I)` of the dual package in terms of the cohomology of `CF`.

## References

* K. A. Frøyshov, *Equivariant aspects of Yang–Mills Floer theory*, Topology 41 (2002),
  Section 2, Theorem 4 and Proposition 2.
-/

public section

noncomputable section

open CategoryTheory Abelian

universe w

namespace TauCeti.Instanton

variable {R : Type*}

section Ring

variable [Ring R]

variable (CF : CochainComplex (ModuleCat R) (ZMod 8)) in
/-- **Frøyshov's reducible maps** on a `ZMod 8`-graded cochain complex `CF` with
`d : CFⁱ → CFⁱ⁺¹`: the maps `δ_F : CF⁴ → R`, `δ'_F ∈ CF¹` and `v_F : CFⁱ → CFⁱ⁺⁴`, satisfying
`δ_F d = 0`, `d δ'_F = 0` and `d v_F - v_F d + 2 δ_F ⊗ δ'_F = 0`. Each map is recorded as a family
over all degrees which vanishes off its degree, so that a structure is determined by `δ_F` on
`CF⁴`, `δ'_F` in `CF¹` and the maps `CFⁱ → CFⁱ⁺⁴`. -/
@[ext]
structure CochainReducibleMaps where
  /-- The map `δ_F`, as a family vanishing outside degree `4`. -/
  δ (i : ZMod 8) : CF.X i →ₗ[R] R
  /-- The element `δ'_F`, as a family vanishing outside degree `1`. -/
  δ' (i : ZMod 8) : CF.X i
  /-- The map `v_F`, as a family `CFⁱ → CFʲ` vanishing unless `j = i + 4`. -/
  v (i j : ZMod 8) : CF.X i →ₗ[R] CF.X j
  δ_eq_zero (i : ZMod 8) (hi : i ≠ 4) : δ i = 0
  δ'_eq_zero (i : ZMod 8) (hi : i ≠ 1) : δ' i = 0
  v_eq_zero (i j : ZMod 8) (hij : j ≠ i + 4) : v i j = 0
  /-- `δ_F d = 0`. -/
  δ_comp_d (i j : ZMod 8) : δ j ∘ₗ (CF.d i j).hom = 0
  /-- `d δ'_F = 0`. -/
  d_δ' (i j : ZMod 8) : (CF.d i j).hom (δ' i) = 0
  /-- `d v_F - v_F d + 2 δ_F ⊗ δ'_F = 0`, as maps `CFⁱ → CFʲ`; only `j = i + 5` carries
  information. -/
  comm (i j : ZMod 8) : (CF.d (j - 1) j).hom ∘ₗ v i (j - 1) - v (i + 1) j ∘ₗ (CF.d i (i + 1)).hom +
    2 • (δ i).smulRight (δ' j) = 0

namespace CochainReducibleMaps

variable {CF : CochainComplex (ModuleCat R) (ZMod 8)} (F : CochainReducibleMaps CF)

/-- The relation `d v_F - v_F d + 2 δ_F ⊗ δ'_F = 0` on an element, for any presentation of the
degrees. -/
lemma d_v_apply {i m n j : ZMod 8} (hm : i + 1 = m) (hn : n + 1 = j) (x : CF.X i) :
    (CF.d n j).hom (F.v i n x) = F.v m j ((CF.d i m).hom x) - (2 * F.δ i x) • F.δ' j := by
  subst hm
  obtain rfl : n = j - 1 := eq_sub_of_add_eq hn
  have h := LinearMap.congr_fun (F.comm i j) x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, LinearMap.zero_apply, two_nsmul] at h
  rw [mul_smul, two_smul]
  linear_combination (norm := abel) h

/-- The relation `v_F d = d v_F + 2 δ_F ⊗ δ'_F` on an element, for any presentation of the
degrees. -/
lemma v_d_apply {i m n j : ZMod 8} (hm : i + 1 = m) (hn : n + 1 = j) (x : CF.X i) :
    F.v m j ((CF.d i m).hom x) = (CF.d n j).hom (F.v i n x) + (2 * F.δ i x) • F.δ' j := by
  rw [F.d_v_apply hm hn, sub_add_cancel]

/-- The iterate `δ_F v_Fᵏ : CFⁱ → R`, vanishing unless `i + 4 k = 4`. -/
def δIter : ℕ → (i : ZMod 8) → CF.X i →ₗ[R] R
  | 0, i => F.δ i
  | k + 1, i => δIter k (i + 4) ∘ₗ F.v i (i + 4)

/-- The iterate `v_Fᵏ δ'_F`, an element of `CFⁱ` vanishing unless `i = 1 + 4 k`. -/
def δ'Iter : ℕ → (i : ZMod 8) → CF.X i
  | 0, i => F.δ' i
  | k + 1, i => F.v (i - 4) i (δ'Iter k (i - 4))

@[simp]
lemma δIter_zero (i : ZMod 8) : F.δIter 0 i = F.δ i := (rfl)

lemma δIter_succ (k : ℕ) (i : ZMod 8) :
    F.δIter (k + 1) i = F.δIter k (i + 4) ∘ₗ F.v i (i + 4) := (rfl)

@[simp]
lemma δ'Iter_zero (i : ZMod 8) : F.δ'Iter 0 i = F.δ' i := (rfl)

/-- `v_Fᵏ⁺¹ δ'_F = v_F (v_Fᵏ δ'_F)`, for any presentation of the degrees. -/
lemma δ'Iter_succ (k : ℕ) {i j : ZMod 8} (h : i + 4 = j) :
    F.δ'Iter (k + 1) j = F.v i j (F.δ'Iter k i) := by
  obtain rfl : i = j - 4 := eq_sub_of_add_eq h
  exact (rfl)

lemma δIter_eq_zero (k : ℕ) {i : ZMod 8} (hi : i + 4 * k ≠ 4) : F.δIter k i = 0 := by
  induction k generalizing i with
  | zero => exact F.δ_eq_zero i (by simpa using hi)
  | succ k ih =>
    rw [δIter_succ, ih fun h ↦ hi (by push_cast; linear_combination h), LinearMap.zero_comp]

lemma δ'Iter_eq_zero (k : ℕ) {i : ZMod 8} (hi : i ≠ 1 + 4 * k) : F.δ'Iter k i = 0 := by
  induction k generalizing i with
  | zero => exact F.δ'_eq_zero i (by simpa using hi)
  | succ k ih =>
    rw [F.δ'Iter_succ k (sub_add_cancel i 4), ih fun h ↦ hi (by push_cast; linear_combination h),
      map_zero]

/-- `δ_F v_Fᵏ⁺¹ = δ_F v_Fᵏ v_F`, for any presentation of the degrees. -/
lemma δIter_succ' (k : ℕ) {i j : ZMod 8} (h : i + 4 = j) :
    F.δIter (k + 1) i = F.δIter k j ∘ₗ F.v i j := by
  subst h
  exact (rfl)

/-! ### Reflection to reducible maps on a chain complex -/

/-- **Reflection of the degrees**: Frøyshov's reducible maps on `CF` are reducible maps
(`TauCeti.Instanton.ReducibleMaps`) on the chain complex with `CF⁵⁻ⁱ` in degree `i`, the
restriction of `CF` along the reflection `i ↦ 5 - i` (`ComplexShape.embeddingDownUpSub`). It
carries `δ_F` on `CF⁴` to `δ` on degree `1`, `δ'_F ∈ CF¹` to `δ'(1)` in degree `4` and `v_F` to
`ν`. The iterates correspond (`TauCeti.Instanton.CochainReducibleMaps.reflect_δIter`,
`TauCeti.Instanton.CochainReducibleMaps.reflect_δ'Iter`), so the vanishing and cocycle lemmas for
the iterates of `CF` follow from those of `TauCeti.Instanton.ReducibleMaps`. -/
def reflect : ReducibleMaps (CF.restriction (ComplexShape.embeddingDownUpSub (ZMod 8) 5)) where
  δ i := F.δ (5 - i)
  δ' i := F.δ' (5 - i)
  ν i j := F.v (5 - i) (5 - j)
  δ_eq_zero i hi := F.δ_eq_zero _ fun h ↦ hi (by linear_combination -h)
  δ'_eq_zero i hi := F.δ'_eq_zero _ fun h ↦ hi (by linear_combination -h)
  ν_eq_zero i j hij := F.v_eq_zero _ _ fun h ↦ hij (by linear_combination h)
  δ_comp_d i j := F.δ_comp_d _ _
  d_δ' i j := F.d_δ' _ _
  comm i j := LinearMap.ext fun x ↦ by
    have h := F.d_v_apply (i := 5 - i) (m := 5 - (i - 1)) (n := 5 - (j + 1)) (j := 5 - j)
      (by ring) (by ring) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, LinearMap.zero_apply, two_nsmul]
    -- the differentials of the restriction are those of `CF` in the reflected degrees, by
    -- definition (`HomologicalComplex.restriction`, `ComplexShape.embeddingDownUpSub`)
    change (CF.d (5 - (j + 1)) (5 - j)).hom _ -
      F.v (5 - (i - 1)) (5 - j) ((CF.d (5 - i) (5 - (i - 1))).hom x) + _ = 0
    rw [h, mul_smul, two_smul]
    abel

@[simp]
lemma reflect_δ (i : ZMod 8) : F.reflect.δ i = F.δ (5 - i) := (rfl)

@[simp]
lemma reflect_δ' (i : ZMod 8) : F.reflect.δ' i = F.δ' (5 - i) := (rfl)

@[simp]
lemma reflect_ν (i j : ZMod 8) : F.reflect.ν i j = F.v (5 - i) (5 - j) := (rfl)

/-- The iterate `δ νᵏ` of the reflected package in degree `i` is `δ_F v_Fᵏ` in degree `5 - i`. -/
@[simp]
lemma reflect_δIter (k : ℕ) (i : ZMod 8) : F.reflect.δIter k i = F.δIter k (5 - i) := by
  induction k generalizing i with
  | zero => rw [ReducibleMaps.δIter_zero, δIter_zero, reflect_δ]
  | succ k ih =>
    rw [ReducibleMaps.δIter_succ, ih, F.δIter_succ' k (by ring : 5 - i + 4 = 5 - (i - 4))]
    rfl

/-- The iterate `νᵏ δ'(1)` of the reflected package in degree `i` is `v_Fᵏ δ'_F` in degree
`5 - i`. -/
@[simp]
lemma reflect_δ'Iter (k : ℕ) (i : ZMod 8) : F.reflect.δ'Iter k i = F.δ'Iter k (5 - i) := by
  induction k generalizing i with
  | zero => rw [ReducibleMaps.δ'Iter_zero, δ'Iter_zero, reflect_δ']
  | succ k ih =>
    rw [F.reflect.δ'Iter_succ k rfl, ih, F.δ'Iter_succ k (by ring : 5 - (i + 4) + 4 = 5 - i)]
    rfl

/-- Every degree is `5 - j` for some `j`. -/
private lemma exists_eq_five_sub (i : ZMod 8) : ∃ j, i = 5 - j := ⟨5 - i, (sub_sub_cancel 5 i).symm⟩

/-- Every `δ_F v_Fᵏ` vanishes outside degrees `0` and `4`. -/
lemma δIter_eq_zero_of_ne (k : ℕ) {i : ZMod 8} (h0 : i ≠ 0) (h4 : i ≠ 4) : F.δIter k i = 0 := by
  obtain ⟨j, rfl⟩ := exists_eq_five_sub i
  rw [← reflect_δIter]
  exact F.reflect.δIter_eq_zero_of_ne k (by rintro rfl; exact h4 (by decide))
    (by rintro rfl; exact h0 (by decide))

/-- Every `v_Fᵏ δ'_F` vanishes outside degrees `1` and `5`. -/
lemma δ'Iter_eq_zero_of_ne (k : ℕ) {i : ZMod 8} (h1 : i ≠ 1) (h5 : i ≠ 5) : F.δ'Iter k i = 0 := by
  obtain ⟨j, rfl⟩ := exists_eq_five_sub i
  rw [← reflect_δ'Iter]
  exact F.reflect.δ'Iter_eq_zero_of_ne k (by rintro rfl; exact h5 (by decide))
    (by rintro rfl; exact h1 (by decide))

/-- `δ_F v_Fʲ v_Fᵏ δ'_F = 0`: the element `v_Fᵏ δ'_F` lies in degree `1` or `5`, where every
`δ_F v_Fʲ` vanishes. -/
@[simp]
lemma δIter_δ'Iter (j k : ℕ) (i : ZMod 8) : F.δIter j i (F.δ'Iter k i) = 0 := by
  obtain ⟨i, rfl⟩ := exists_eq_five_sub i
  rw [← reflect_δIter, ← reflect_δ'Iter, ReducibleMaps.δIter_δ'Iter]

/-- `δ_F v_Fᵏ d = 0`: the maps `δ_F v_Fᵏ` vanish on coboundaries. -/
@[simp]
lemma δIter_d (k : ℕ) (i j : ZMod 8) (x : CF.X i) : F.δIter k j ((CF.d i j).hom x) = 0 := by
  obtain ⟨i, rfl⟩ := exists_eq_five_sub i
  obtain ⟨j, rfl⟩ := exists_eq_five_sub j
  rw [← reflect_δIter]
  exact F.reflect.δIter_d k i j x

/-- `d v_Fᵏ δ'_F = 0`: the elements `v_Fᵏ δ'_F` are cocycles. -/
@[simp]
lemma d_δ'Iter (k : ℕ) (i j : ZMod 8) : (CF.d i j).hom (F.δ'Iter k i) = 0 := by
  obtain ⟨i, rfl⟩ := exists_eq_five_sub i
  obtain ⟨j, rfl⟩ := exists_eq_five_sub j
  rw [← reflect_δ'Iter]
  exact F.reflect.d_δ'Iter k i j

/-! ### The cohomology classes `[v_Fᵏ δ'_F]` and the forms `δ_F v_Fᵏ` on cohomology -/

/-- The form `δ_F v_Fᵏ` on the cohomology `Hⁱ(CF)`, vanishing unless `i + 4 k = 4`. -/
def homologyδ (k : ℕ) (i : ZMod 8) : CF.homology i →ₗ[R] R :=
  (CF.moduleCatKerHomologyClass (CochainComplex.next _ i)).liftOfSurjective
    (CF.moduleCatKerHomologyClass_surjective _)
    ⟨F.δIter k i ∘ₗ Submodule.subtype _, fun z hz ↦ by
      obtain ⟨⟨_, y, rfl⟩, rfl⟩ := (CF.exact_inclusion_moduleCatKerHomologyClass _
        (CochainComplex.prev _ i) z).1 hz
      exact F.δIter_d k _ _ y⟩

/-- The form `δ_F v_Fᵏ` on cohomology evaluates `δ_F v_Fᵏ` on a representing cocycle. -/
@[simp]
lemma homologyδ_moduleCatKerHomologyClass (k : ℕ) (i : ZMod 8)
    (z : LinearMap.ker (CF.d i (i + 1)).hom) :
    F.homologyδ k i (CF.moduleCatKerHomologyClass (CochainComplex.next _ i) z) = F.δIter k i z :=
  LinearMap.equivOfSurjective_apply _ _

/-- The cohomology class `[v_Fᵏ δ'_F]` in degree `i`, vanishing unless `i = 1 + 4 k`. -/
def homologyδ' (k : ℕ) (i : ZMod 8) : CF.homology i :=
  CF.moduleCatKerHomologyClass (CochainComplex.next _ i) ⟨F.δ'Iter k i, F.d_δ'Iter k i (i + 1)⟩

lemma homologyδ'_def (k : ℕ) (i : ZMod 8) :
    F.homologyδ' k i = CF.moduleCatKerHomologyClass (CochainComplex.next _ i)
      ⟨F.δ'Iter k i, F.d_δ'Iter k i (i + 1)⟩ :=
  (rfl)

/-- The form `δ_F v_Fᵏ` on cohomology vanishes unless `i + 4 k = 4`. -/
lemma homologyδ_eq_zero (k : ℕ) {i : ZMod 8} (hi : i + 4 * k ≠ 4) : F.homologyδ k i = 0 :=
  LinearMap.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := CF.moduleCatKerHomologyClass_surjective (CochainComplex.next _ i) x
    rw [homologyδ_moduleCatKerHomologyClass, F.δIter_eq_zero k hi, LinearMap.zero_apply,
      LinearMap.zero_apply]

/-- The class `[v_Fᵏ δ'_F]` vanishes unless `i = 1 + 4 k`. -/
lemma homologyδ'_eq_zero (k : ℕ) {i : ZMod 8} (hi : i ≠ 1 + 4 * k) : F.homologyδ' k i = 0 := by
  rw [homologyδ'_def, ← map_zero (CF.moduleCatKerHomologyClass (CochainComplex.next _ i))]
  exact congrArg _ (Subtype.ext (F.δ'Iter_eq_zero k hi))

/-- `δ_F v_Fʲ [v_Fᵏ δ'_F] = 0`: the forms `δ_F v_Fʲ` on cohomology vanish on the classes
`[v_Fᵏ δ'_F]`. -/
@[simp]
lemma homologyδ_homologyδ' (j k : ℕ) (i : ZMod 8) : F.homologyδ j i (F.homologyδ' k i) = 0 := by
  rw [homologyδ'_def, homologyδ_moduleCatKerHomologyClass]
  exact F.δIter_δ'Iter j k i

end CochainReducibleMaps

end Ring

namespace CochainReducibleMaps

variable [CommRing R] {CF : CochainComplex (ModuleCat R) (ZMod 8)} (F : CochainReducibleMaps CF)

/-- The **dual** of Frøyshov's reducible maps: the reducible maps on the dual chain complex
`Cᵢ = (CFⁱ)^∨` given by `ν = v_F^∨`, `δ = (δ'_F)^∨`, the evaluation at `δ'_F`, and
`δ'(1) = -δ_F`. -/
def dual : ReducibleMaps CF.dual where
  δ i := Module.Dual.eval R (CF.X i) (F.δ' i)
  δ' i := -F.δ i
  ν i j := (F.v j i).dualMap
  δ_eq_zero i hi := by rw [F.δ'_eq_zero i hi, map_zero]
  δ'_eq_zero i hi := by rw [F.δ_eq_zero i hi, neg_zero]
  ν_eq_zero i j hij := by
    rw [F.v_eq_zero j i hij]
    ext f x
    simp
  δ_comp_d i j := by
    ext f
    simp [F.d_δ']
  d_δ' i j := by
    ext x
    simpa using LinearMap.congr_fun (F.δ_comp_d j i) x
  comm i j := by
    ext f x
    have h := congrArg f (F.d_v_apply rfl (sub_add_cancel i 1) x)
    simp only [map_sub, map_smul, smul_eq_mul] at h
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.zero_apply,
      ModuleCat.hom_ofHom, LinearMap.dualMap_apply, Module.Dual.eval_apply,
      LinearMap.neg_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    linear_combination -h

@[simp]
lemma dual_δ (i : ZMod 8) : F.dual.δ i = Module.Dual.eval R (CF.X i) (F.δ' i) := (rfl)

@[simp]
lemma dual_δ' (i : ZMod 8) : F.dual.δ' i = -F.δ i := (rfl)

@[simp]
lemma dual_ν (i j : ZMod 8) : F.dual.ν i j = (F.v j i).dualMap := (rfl)

/-- The iterate `δ νᵏ` of the dual package is the evaluation at `v_Fᵏ δ'_F`. -/
@[simp]
theorem dual_δIter (k : ℕ) (i : ZMod 8) :
    F.dual.δIter k i = Module.Dual.eval R (CF.X i) (F.δ'Iter k i) := by
  induction k generalizing i with
  | zero => rw [ReducibleMaps.δIter_zero, δ'Iter_zero, dual_δ]
  | succ k ih =>
    ext f
    simp [ReducibleMaps.δIter_succ, ih, F.δ'Iter_succ k (sub_add_cancel i 4)]

/-- The iterate `νᵏ δ'(1)` of the dual package is `-δ_F v_Fᵏ`. -/
@[simp]
theorem dual_δ'Iter (k : ℕ) (i : ZMod 8) : F.dual.δ'Iter k i = -F.δIter k i := by
  induction k generalizing i with
  | zero => rw [ReducibleMaps.δ'Iter_zero, δIter_zero, dual_δ']
  | succ k ih =>
    rw [F.dual.δ'Iter_succ k rfl, ih, δIter_succ, dual_ν, map_neg, LinearMap.dualMap_apply']

/-! ### The reducible maps across the universal coefficient sequence -/

/-- **`δⱼ` is the pairing with `[v_Fʲ δ'_F]`**: the map `δⱼ` of the dual package on `Hᵢ(CF^∨)`
evaluates the form a class induces on `Hⁱ(CF)` at the cohomology class of `v_Fʲ δ'_F`. In
particular it vanishes on the kernel of the Kronecker map, the `Ext` term. -/
theorem dual_homologyδ_apply (k : ℕ) (i : ZMod 8) (x : CF.dual.homology i) :
    F.dual.homologyδ k i x = CF.dualKronecker i x (F.homologyδ' k i) := by
  obtain ⟨f, rfl⟩ := CF.dual.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
  rw [ReducibleMaps.homologyδ_moduleCatKerHomologyClass, homologyδ'_def,
    HomologicalComplex.dualKronecker_moduleCatKerHomologyClass, dual_δIter, Module.Dual.eval_apply]

/-- **`δ'ⱼ` induces `-δ_F v_Fʲ`**: the class `δ'ⱼ` of the dual package induces the form
`-δ_F v_Fʲ` on `Hⁱ(CF)`. -/
@[simp]
theorem dualKronecker_dual_homologyδ' (k : ℕ) (i : ZMod 8) :
    CF.dualKronecker i (F.dual.homologyδ' k i) = -F.homologyδ k i := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨z, rfl⟩ := CF.moduleCatKerHomologyClass_surjective (CochainComplex.next _ i) z
  rw [ReducibleMaps.homologyδ'_def, HomologicalComplex.dualKronecker_moduleCatKerHomologyClass,
    LinearMap.neg_apply, homologyδ_moduleCatKerHomologyClass]
  exact LinearMap.congr_fun (F.dual_δ'Iter k i) z

/-- A class of `Hᵢ(CF^∨)` lies in the reduced cycles `Z(I)` of the dual package exactly when the
form it induces on `Hⁱ(CF)` vanishes on every class `[v_Fʲ δ'_F]`. -/
theorem mem_dual_reducedCycles_iff {i : ZMod 8} {x : CF.dual.homology i} :
    x ∈ F.dual.reducedCycles i ↔ ∀ k, CF.dualKronecker i x (F.homologyδ' k i) = 0 := by
  simp only [ReducibleMaps.mem_reducedCycles_iff, dual_homologyδ_apply]

/-- The kernel of the Kronecker map `Hᵢ(CF^∨) → Hom(Hⁱ(CF), R)` lies in the reduced cycles `Z(I)`
of the dual package. -/
theorem ker_dualKronecker_le_dual_reducedCycles (i : ZMod 8) :
    LinearMap.ker (CF.dualKronecker i) ≤ F.dual.reducedCycles i := fun x hx ↦
  F.mem_dual_reducedCycles_iff.2 fun k ↦ by rw [LinearMap.mem_ker.1 hx, LinearMap.zero_apply]

/-- **The `Ext` term lies in `Z(I)`**: the image of `Ext¹(Hⁱ⁺¹(CF), R) → Hᵢ(CF^∨)` lies in the
reduced cycles of the dual package, since it is the kernel of the Kronecker map. Over `ℤ` this is
where the torsion of `Hⁱ⁺¹(CF)` enters `Hᵢ(CF^∨)`. -/
theorem range_extToDualHomology_le_dual_reducedCycles [HasExt.{w} (ModuleCat R)] (i : ZMod 8)
    [Projective (CF.cycles (i + 1))] [IsSplitMono (CF.iCycles (i + 1))] :
    LinearMap.range (CF.extToDualHomology.{w} i) ≤ F.dual.reducedCycles i := by
  rintro _ ⟨e, rfl⟩
  exact F.ker_dualKronecker_le_dual_reducedCycles i
    ((CF.exact_extToDualHomology_dualKronecker i _).2 ⟨e, rfl⟩)

/-- **The image of `B(I)`**: the Kronecker map carries the reduced boundaries `B(I)` of the dual
package onto the span of the forms `δ_F v_Fʲ` on `Hⁱ(CF)`. -/
theorem map_dualKronecker_dual_reducedBoundaries (i : ZMod 8) :
    (F.dual.reducedBoundaries i).map (CF.dualKronecker i) =
      Submodule.span R (Set.range fun k ↦ F.homologyδ k i) := by
  rw [ReducibleMaps.reducedBoundaries_def, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, dualKronecker_dual_homologyδ']
  rw [← Set.neg_range, Submodule.span_neg]

end CochainReducibleMaps

end TauCeti.Instanton
