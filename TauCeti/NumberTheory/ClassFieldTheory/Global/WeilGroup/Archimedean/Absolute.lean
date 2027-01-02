/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Archimedean.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Real
import TauCeti.FieldTheory.IntermediateField.Inclusion
import TauCeti.NumberTheory.NumberField.ComplexEmbedding.IsReal

/-!
# The local Weil maps into the global Weil group at the infinite places

Let `K` be a number field with separable closure `Kˢ` and global Weil group `W_K`, the inverse limit
of the relative Weil groups `W_{L/K}`. This file constructs the local Weil map at an infinite place
`v` of `K`, a continuous homomorphism from the Weil group of the completion `K_v` to `W_K`. It
depends on a complex embedding `τ` of `Kˢ` above `v`.

* If `v` is complex, the Weil group of `K_v` is `W_ℂ = ℂˣ`. The local Weil map is determined by its
  composites with `W_K → W_{L/K}`, which are `z ↦ z⁻¹` followed by the homomorphisms `ℂˣ → C_L` of
  the restrictions of `τ` to `L`.
* If `v` is real, the Weil group of `K_v` is `W_ℝ`, which contains `ℂˣ` with index `2`. The local
  Weil map extends the map `W_ℂ → W_K` of `τ`, and lies over the homomorphism
  `Gal(ℂ/ℝ) → Gal(Kˢ/K)` given by `τ`. It is unique up to conjugation by an element of the kernel
  of `W_K → Gal(Kˢ/K)`.

For a real place, the local Weil map to a single `W_{L/K}` is not determined by its restriction to
`ℂˣ` if `τ` is real on `L`. In the limit this case does not occur, because `Kˢ` is
algebraically closed and has no real embedding.

Conjugation by an element of `W_K` with image `σ` in `Gal(Kˢ/K)` takes the local Weil maps of `τ` to
those of `τ ∘ σ⁻¹`, up to conjugation by an element of the kernel in the real case.

The inverses are those of the arithmetic local Artin maps of `ℂ` and `ℝ`: the maps
`W_{L/K} → C_K` belong to the arithmetic normalization of reciprocity, and `W_ℂ = ℂˣ` and
`W_ℝ^ab ≅ ℝˣ` to the geometric one.

## Main definitions

All in the namespace `TauCeti.ClassFieldTheory`:

* `globalComplexWeilMap τ`: the local Weil map `W_ℂ → W_K` of a complex embedding `τ` of `Kˢ`.
* `globalRealWeilMap hτ`: the local Weil map `W_ℝ → W_K` of a complex embedding `τ` of `Kˢ` whose
  restriction to `K` is real.

## Main results

* `AlgHom.globalWeilToRelative_globalComplexWeilMap` and
  `AlgHom.exists_globalWeilToRelative_globalRealWeilMap_eq_conj`: the composites with
  `W_K → W_{L/K}` are the local Weil maps of the relative Weil groups, for `W_ℝ` up to conjugation
  by an element of `C_L`.

In the namespace `TauCeti.ClassFieldTheory`:

* `eq_globalComplexWeilMap_iff` and `exists_eq_conj_globalRealWeilMap`: uniqueness.
* `mul_globalComplexWeilMap_mul_inv` and `exists_globalRealWeilMap_eq_conj`: the change of `τ` by
  the image of an element of `W_K`.
* `globalWeilToAbsolute_globalComplexWeilMap` and
  `globalWeilToAbsoluteGaloisGroup_globalComplexWeilMap`: the local Weil map of a complex embedding
  has trivial image in the absolute Galois group.
* `apply_globalWeilToAbsolute_globalRealWeilMap` and
  `map_globalWeilToAbsolute_range_globalRealWeilMap`: the local Weil map at a real place lies over
  the homomorphism `Gal(ℂ/ℝ) → Gal(Kˢ/K)`, whose image is the decomposition group of the place
  of `τ`.
* `globalWeilToAbsoluteGaloisGroup_globalRealWeilMap`: in terms of the absolute Galois group
  `Gal(Kᵃˡᵍ/K)`, this homomorphism is the decomposition map
  `NumberField.ComplexEmbedding.IsReal.decompositionMap`.
* `globalComplexWeilMap_injective` and `globalRealWeilMap_injective`: the local Weil maps are
  injective.

Compatibility with the homomorphisms `W_{L/K} → C_K` to the idele class group:

* `AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative_globalComplexWeilMap` and
  `AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative_globalRealWeilMap`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open GroupExtension NumberField NumberField.ComplexEmbedding NumberField.InfinitePlace
open TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-! ### The local Weil map of a complex embedding -/

private theorem exists_globalComplexWeilMap (τ : SeparableClosure K →+* ℂ) :
    ∃ φ : WeilGroupComplex →ₜ* GlobalWeilGroup K,
      ∀ (L : FiniteGaloisIntermediateField K (SeparableClosure K)) (z : WeilGroupComplex),
        L.toIntermediateField.val.globalWeilToRelative (φ z) =
          relativeComplexWeilMap K (τ.comp (L.toIntermediateField.val : L →+* _)) z := by
  obtain ⟨φ, hφ⟩ := exists_forall_isKerConj_globalWeilToRelative (K := K)
    (fun L ↦ relativeComplexWeilMap K (τ.comp (L.toIntermediateField.val : L →+* _)))
    fun L M h ↦ GroupExtension.isKerConj_iff.2 ⟨1, fun z ↦ by
      rw [AlgHom.relativeGlobalWeilTransition_relativeComplexWeilMap, map_one, one_mul, inv_one,
        mul_one, RingHom.comp_assoc, ← AlgHom.comp_toRingHom, IntermediateField.val_comp_inclusion]⟩
  refine ⟨φ, fun L z ↦ ?_⟩
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 (hφ L)
  rw [hc, inl_mul_relativeComplexWeilMap_mul_inv]

/-- **The local Weil map `W_ℂ → W_K` of a complex embedding** `τ` of `Kˢ`. For every finite Galois
extension `L/K` with an embedding `ι : L → Kˢ` its composite with `W_K → W_{L/K}` is the local
Weil map `relativeComplexWeilMap` of the embedding `τ ∘ ι`
(`AlgHom.globalWeilToRelative_globalComplexWeilMap`), and this determines it
(`eq_globalComplexWeilMap_iff`). If the place of `K` below that of `τ` is real, it extends to `W_ℝ`
(`globalRealWeilMap`). -/
def globalComplexWeilMap (τ : SeparableClosure K →+* ℂ) : WeilGroupComplex →ₜ* GlobalWeilGroup K :=
  (exists_globalComplexWeilMap τ).choose

/-- **The composite `W_ℂ → W_K → W_{L/K}`** is the local Weil map of the composite embedding of
`L`. -/
@[simp]
theorem _root_.AlgHom.globalWeilToRelative_globalComplexWeilMap {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) (τ : SeparableClosure K →+* ℂ)
    (z : WeilGroupComplex) :
    ι.globalWeilToRelative (globalComplexWeilMap τ z) =
      relativeComplexWeilMap K (τ.comp (ι : L →+* SeparableClosure K)) z := by
  obtain ⟨M, i, c, hi, hc⟩ := ι.exists_val_comp_eq_and_globalWeilToRelative_eq_conj
  rw [hc, globalComplexWeilMap, (exists_globalComplexWeilMap τ).choose_spec M z,
    AlgHom.relativeGlobalWeilTransition_relativeComplexWeilMap, RingHom.comp_assoc,
    ← AlgHom.comp_toRingHom, hi, inl_mul_relativeComplexWeilMap_mul_inv]

/-- **Uniqueness of the local Weil map of a complex embedding**: the image of `z` in `W_K` is the
only element whose image in `W_{L/K}` is the image of `z` under the local Weil map of the
restriction of `τ` to `L`, for all finite Galois extensions `L/K` in `Kˢ`. -/
theorem eq_globalComplexWeilMap_iff {τ : SeparableClosure K →+* ℂ} {z : WeilGroupComplex}
    {w : GlobalWeilGroup K} :
    w = globalComplexWeilMap τ z ↔
      ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
        L.toIntermediateField.val.globalWeilToRelative w =
          relativeComplexWeilMap K (τ.comp (L.toIntermediateField.val : L →+* _)) z := by
  refine ⟨fun h L ↦ by rw [h, AlgHom.globalWeilToRelative_globalComplexWeilMap], fun h ↦
    eq_of_forall_globalWeilToRelative_eq K fun L ↦ ?_⟩
  rw [h, AlgHom.globalWeilToRelative_globalComplexWeilMap]

/-- The local Weil map of a complex embedding lies over the trivial homomorphism to the absolute
Galois group. -/
@[simp]
theorem globalWeilToAbsolute_globalComplexWeilMap (τ : SeparableClosure K →+* ℂ)
    (z : WeilGroupComplex) : globalWeilToAbsolute K (globalComplexWeilMap τ z) = 1 :=
  (globalWeilToAbsolute_eq_iff K).2 fun L ↦ by
    rw [AlgHom.globalWeilToRelative_globalComplexWeilMap, rightHom_relativeComplexWeilMap, map_one]

/-- The local Weil map of a complex embedding has trivial image in the absolute Galois group
`Gal(Kᵃˡᵍ/K)`. -/
@[simp]
theorem globalWeilToAbsoluteGaloisGroup_globalComplexWeilMap (τ : SeparableClosure K →+* ℂ)
    (z : WeilGroupComplex) : globalWeilToAbsoluteGaloisGroup K (globalComplexWeilMap τ z) = 1 := by
  rw [globalWeilToAbsoluteGaloisGroup_apply, globalWeilToAbsolute_globalComplexWeilMap, map_one]

/-- **Conjugation in `W_K` permutes the local Weil maps**: conjugation by an element with image `σ`
in the absolute Galois group takes the local Weil map of `τ` to that of `τ ∘ σ⁻¹`. -/
theorem mul_globalComplexWeilMap_mul_inv (τ : SeparableClosure K →+* ℂ) (w : GlobalWeilGroup K)
    (z : WeilGroupComplex) :
    w * globalComplexWeilMap τ z * w⁻¹ = globalComplexWeilMap
      (τ.comp ((globalWeilToAbsolute K w).symm : SeparableClosure K →+* SeparableClosure K)) z := by
  refine eq_globalComplexWeilMap_iff.2 fun L ↦ ?_
  rw [map_mul, map_mul, map_inv, AlgHom.globalWeilToRelative_globalComplexWeilMap,
    mul_relativeComplexWeilMap_mul_inv, AlgHom.rightHom_globalWeilToRelative]
  congr 2
  refine RingHom.ext fun y ↦ ?_
  simp only [RingHom.comp_apply, RingHom.coe_coe]
  refine congrArg τ ?_
  -- The inverse of an automorphism in the Galois group is its inverse as an equivalence.
  have h := L.toIntermediateField.val.restrictNormalHom_commutes (globalWeilToAbsolute K w)⁻¹ y
  rwa [map_inv] at h

/-- The local Weil map of the conjugate embedding is that of `τ` composed with complex
conjugation. -/
@[simp]
theorem globalComplexWeilMap_conjugate (τ : SeparableClosure K →+* ℂ) (z : WeilGroupComplex) :
    globalComplexWeilMap (conjugate τ) z = globalComplexWeilMap τ (star z) :=
  .symm <| eq_globalComplexWeilMap_iff.2 fun L ↦ by
    rw [AlgHom.globalWeilToRelative_globalComplexWeilMap, ← relativeComplexWeilMap_conjugate,
      ComplexEmbedding.conjugate_comp]

/-- The local Weil map `W_ℂ → W_K` is injective. -/
theorem globalComplexWeilMap_injective (τ : SeparableClosure K →+* ℂ) :
    Function.Injective (globalComplexWeilMap τ) := fun z z' h ↦ by
  obtain ⟨M, -, hM⟩ := (⊥ : FiniteGaloisIntermediateField K _).exists_le_and_not_isReal_comp_val
    (IsTotallyComplex.complexEmbedding_not_isReal τ)
  refine relativeComplexWeilMap_injective (K := K) hM ?_
  rw [← AlgHom.globalWeilToRelative_globalComplexWeilMap, h,
    AlgHom.globalWeilToRelative_globalComplexWeilMap]

/-- **Reciprocity at a complex embedding**: for every finite Galois extension `L/K` the composite
`W_ℂ → W_K → W_{L/K} → C_K` is `z ↦ z⁻¹`, the inverse of the arithmetic local Artin map of `ℂ`,
followed by the homomorphism `ℂˣ → C_K` of the restriction of `τ` to `K`. -/
theorem _root_.AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative_globalComplexWeilMap
    {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (τ : SeparableClosure K →+* ℂ) (z : WeilGroupComplex) :
    relativeGlobalWeilToIdeleClass K L (ι.globalWeilToRelative (globalComplexWeilMap τ z)) =
      complexIdeleClassMap (τ.comp (algebraMap K (SeparableClosure K))) z⁻¹ := by
  rw [AlgHom.globalWeilToRelative_globalComplexWeilMap,
    relativeGlobalWeilToIdeleClass_relativeComplexWeilMap, RingHom.comp_assoc,
    AlgHom.comp_algebraMap]

/-! ### The local Weil map at a real place -/

section Real

open WeilGroupReal

variable {τ : SeparableClosure K →+* ℂ}

omit [NumberField K] in
/-- The restriction to `K` of an embedding `τ ∘ ι` of `L` is that of `τ`. -/
private theorem isReal_comp_comp (hτ : ComplexEmbedding.IsReal
      (τ.comp (algebraMap K (SeparableClosure K)))) {L : Type} [Field L] [Algebra K L]
    (ι : L →ₐ[K] SeparableClosure K) :
    ComplexEmbedding.IsReal ((τ.comp (ι : L →+* SeparableClosure K)).comp (algebraMap K L)) := by
  rwa [RingHom.comp_assoc, AlgHom.comp_algebraMap]

private theorem exists_globalRealWeilMap
    (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K (SeparableClosure K)))) :
    ∃ φ : WeilGroupReal →ₜ* GlobalWeilGroup K,
      ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
        (relativeGlobalWeilExtension K L).IsKerConj
          (fun x ↦ L.toIntermediateField.val.globalWeilToRelative (φ x))
          (relativeRealWeilMap (isReal_comp_comp hτ L.toIntermediateField.val)) :=
  exists_forall_isKerConj_globalWeilToRelative _ fun _ M h ↦ by
    simpa only [RingHom.comp_assoc, ← AlgHom.comp_toRingHom, IntermediateField.val_comp_inclusion]
      using AlgHom.isKerConj_relativeGlobalWeilTransition_relativeRealWeilMap
        (IntermediateField.inclusion h) (isReal_comp_comp hτ M.toIntermediateField.val)

/-- **The local Weil map `W_ℝ → W_K` at a real place** `v` of `K`. It depends on a complex embedding
`τ` of `Kˢ` above `v`. On `W_ℂ = ℂˣ` it is the local Weil map of `τ`
(`globalRealWeilMap_includeComplex`), and it lies over the homomorphism from `Gal(ℂ/ℝ)` to
`Gal(Kˢ/K)` given by `τ` (`apply_globalWeilToAbsolute_globalRealWeilMap`). Its composites with
`W_K → W_{L/K}` are the local Weil maps `relativeRealWeilMap`, up to conjugation by `C_L`
(`AlgHom.exists_globalWeilToRelative_globalRealWeilMap_eq_conj`). It is a choice of such a
homomorphism, which is unique up to conjugation by an element with trivial image in `Gal(Kˢ/K)`
(`exists_eq_conj_globalRealWeilMap`). -/
def globalRealWeilMap
    (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K (SeparableClosure K)))) :
    WeilGroupReal →ₜ* GlobalWeilGroup K :=
  (exists_globalRealWeilMap hτ).choose

variable (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K (SeparableClosure K))))

/-- **The composite `W_ℝ → W_K → W_{L/K}`** is the local Weil map of the composite embedding of `L`,
up to conjugation by an element of `C_L`. -/
theorem _root_.AlgHom.exists_globalWeilToRelative_globalRealWeilMap_eq_conj {L : Type} [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ x, ι.globalWeilToRelative (globalRealWeilMap hτ x) =
      (relativeGlobalWeilExtension K L).inl c *
        relativeRealWeilMap (τ := τ.comp (ι : L →+* SeparableClosure K))
          (by rwa [RingHom.comp_assoc, AlgHom.comp_algebraMap]) x *
          ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  obtain ⟨M, i, c, rfl, hc⟩ := ι.exists_val_comp_eq_and_globalWeilToRelative_eq_conj
  obtain ⟨d, hd⟩ := GroupExtension.isKerConj_iff.1 ((exists_globalRealWeilMap hτ).choose_spec M)
  obtain ⟨d', -, hd'⟩ := i.exists_relativeGlobalWeilTransition_inl_eq d
  obtain ⟨e, he⟩ := GroupExtension.isKerConj_iff.1 <|
    i.isKerConj_relativeGlobalWeilTransition_relativeRealWeilMap
      (isReal_comp_comp hτ M.toIntermediateField.val)
  refine ⟨c * d' * e, fun x ↦ ?_⟩
  rw [hc, globalRealWeilMap, hd, map_mul, map_mul, map_inv, hd', he, map_mul, map_mul]
  simp only [mul_assoc, mul_inv_rev, RingHom.comp_assoc, ← AlgHom.comp_toRingHom]

/-- On `W_ℂ` the local Weil map at a real place is that of the embedding `τ`. -/
@[simp]
theorem globalRealWeilMap_includeComplex (z : WeilGroupComplex) :
    globalRealWeilMap hτ (includeComplex z) = globalComplexWeilMap τ z := by
  refine eq_globalComplexWeilMap_iff.2 fun L ↦ ?_
  obtain ⟨c, hc⟩ :=
    L.toIntermediateField.val.exists_globalWeilToRelative_globalRealWeilMap_eq_conj hτ
  rw [hc, relativeRealWeilMap_includeComplex, inl_mul_relativeComplexWeilMap_mul_inv]

/-- **The local Weil map lies over the Galois groups**: the image of `x ∈ W_ℝ` in `Gal(Kˢ/K)` is the
automorphism of `Kˢ` that the image of `x` in `Gal(ℂ/ℝ)` induces through `τ`. -/
theorem apply_globalWeilToAbsolute_globalRealWeilMap (x : WeilGroupReal) (y : SeparableClosure K) :
    τ (globalWeilToAbsolute K (globalRealWeilMap hτ x) y) = toGalois x (τ y) := by
  let ι := (FiniteGaloisIntermediateField.adjoin K {y}).toIntermediateField.val
  let y' : FiniteGaloisIntermediateField.adjoin K {y} :=
    ⟨y, FiniteGaloisIntermediateField.subset_adjoin K {y} rfl⟩
  have hy' : ι y' = y := IntermediateField.val_mk _ _
  obtain ⟨c, hc⟩ := ι.exists_globalWeilToRelative_globalRealWeilMap_eq_conj hτ
  have h := congrArg (relativeGlobalWeilExtension K _).rightHom (hc x)
  rw [AlgHom.rightHom_globalWeilToRelative, map_mul, map_mul, map_inv, rightHom_inl, one_mul,
    inv_one, mul_one] at h
  have hy := ι.restrictNormalHom_commutes (globalWeilToAbsolute K (globalRealWeilMap hτ x)) y'
  have hx := apply_rightHom_relativeRealWeilMap (isReal_comp_comp hτ ι) x y'
  rwa [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, ← h, hy, hy'] at hx

/-- **The local Weil map at a real place lies over the decomposition map**
`Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)`. -/
@[simp]
theorem globalWeilToAbsoluteGaloisGroup_globalRealWeilMap (x : WeilGroupReal) :
    globalWeilToAbsoluteGaloisGroup K (globalRealWeilMap hτ x) =
      hτ.decompositionMap (toGalois x) := by
  refine (absoluteGaloisGroupRestrictEquiv K).injective (AlgEquiv.ext fun y ↦ τ.injective ?_)
  rw [absoluteGaloisGroupRestrictEquiv_globalWeilToAbsoluteGaloisGroup,
    apply_globalWeilToAbsolute_globalRealWeilMap, hτ.apply_decompositionMap]

/-- The image of `j` lies over the complex conjugation of the embedding `τ`. -/
theorem isConj_globalWeilToAbsolute_globalRealWeilMap_j :
    IsConj τ (globalWeilToAbsolute K (globalRealWeilMap hτ j)) :=
  RingHom.ext fun y ↦ by
    simpa using (apply_globalWeilToAbsolute_globalRealWeilMap hτ j y).symm

/-- **The image of the local Weil map in the absolute Galois group** is the decomposition group of
the place of `τ`. -/
theorem map_globalWeilToAbsolute_range_globalRealWeilMap :
    (globalRealWeilMap hτ : WeilGroupReal →* _).range.map
        (globalWeilToAbsolute K : GlobalWeilGroup K →* AbsoluteGaloisGroup K) =
      MulAction.stabilizer Gal(SeparableClosure K/K) (mk τ) := by
  rw [← (isConj_globalWeilToAbsolute_globalRealWeilMap_j hτ).zpowers_eq_stabilizer_mk,
    MonoidHom.map_range]
  exact range_eq_zpowers_of_includeComplex fun z ↦ by simp

/-- An element of `W_ℝ` has trivial image in the absolute Galois group exactly when it lies
in `ℂˣ`. -/
@[simp]
theorem globalWeilToAbsolute_globalRealWeilMap_eq_one_iff {x : WeilGroupReal} :
    globalWeilToAbsolute K (globalRealWeilMap hτ x) = 1 ↔ x ∈ includeComplex.range := by
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul x
  · simp
  · refine iff_of_false (fun h ↦
      IsTotallyComplex.complexEmbedding_not_isReal τ ((isConj_one_iff (k := K)).1 ?_))
      (j_mul_includeComplex_notMem_range_includeComplex z)
    rw [map_mul, map_mul, globalRealWeilMap_includeComplex,
      globalWeilToAbsolute_globalComplexWeilMap, mul_one] at h
    exact h ▸ isConj_globalWeilToAbsolute_globalRealWeilMap_j hτ

/-- **The local Weil map `W_ℝ → W_K` is injective.** -/
theorem globalRealWeilMap_injective : Function.Injective (globalRealWeilMap hτ) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := (globalWeilToAbsolute_globalRealWeilMap_eq_one_iff hτ).1 (by rw [hx, map_one])
  rw [globalRealWeilMap_includeComplex] at hx
  rw [(injective_iff_map_eq_one _).1 (globalComplexWeilMap_injective τ) z hx, map_one]

/-- **Uniqueness of the local Weil map at a real place.** A homomorphism `W_ℝ → W_K` that is the
local Weil map of `τ` on `W_ℂ` is `globalRealWeilMap hτ` followed by the conjugation by an element
with trivial image in the absolute Galois group. In particular it is continuous. -/
theorem exists_eq_conj_globalRealWeilMap {φ : WeilGroupReal →* GlobalWeilGroup K}
    (hφ : ∀ z, φ (includeComplex z) = globalComplexWeilMap τ z) :
    ∃ w, globalWeilToAbsolute K w = 1 ∧ ∀ x, φ x = w * globalRealWeilMap hτ x * w⁻¹ := by
  refine exists_eq_conj_of_forall_isKerConj_globalWeilToRelative fun L ↦ ?_
  -- The two maps to `W_{M/K}` are conjugate for an extension `M` of `L` on which `τ` is not real.
  obtain ⟨M, hLM, hM⟩ := L.exists_le_and_not_isReal_comp_val
    (IsTotallyComplex.complexEmbedding_not_isReal τ)
  let ι := M.toIntermediateField.val
  let i : L →ₐ[K] M := IntermediateField.inclusion hLM
  obtain ⟨a, ha⟩ := GroupExtension.isKerConj_iff.1 <|
    isKerConj_relativeRealWeilMap_of_forall_apply_includeComplex_eq (isReal_comp_comp hτ ι) hM
      (φ := (ι.globalWeilToRelative : GlobalWeilGroup K →* _).comp φ) fun z ↦ by
        rw [MonoidHom.comp_apply, hφ, MonoidHom.coe_ofClass,
          AlgHom.globalWeilToRelative_globalComplexWeilMap]
  obtain ⟨b, hb⟩ := ι.exists_globalWeilToRelative_globalRealWeilMap_eq_conj hτ
  have hab (x : WeilGroupReal) : ι.globalWeilToRelative (φ x) =
      (relativeGlobalWeilExtension K M).inl (a * b⁻¹) *
        ι.globalWeilToRelative (globalRealWeilMap hτ x) *
          ((relativeGlobalWeilExtension K M).inl (a * b⁻¹))⁻¹ := by
    refine (ha x).trans ?_
    rw [hb, map_mul, map_inv]
    group
  -- Apply the transition map to `W_{L/K}`.
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 <|
    ι.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative i
  obtain ⟨d, -, hd⟩ := i.exists_relativeGlobalWeilTransition_inl_eq (a * b⁻¹)
  have hi : ι.comp i = L.toIntermediateField.val :=
    IntermediateField.val_comp_inclusion hLM
  refine GroupExtension.isKerConj_iff.2 ⟨c⁻¹ * d * c, fun x ↦ ?_⟩
  have h := congrArg i.relativeGlobalWeilTransition (hab x)
  rw [map_mul, map_mul, map_inv, hd, hc, hc, hi, mul_inv_eq_iff_eq_mul,
    ← eq_inv_mul_iff_mul_eq] at h
  rw [h, map_mul, map_mul, map_inv]
  group

/-- **Changing the embedding conjugates the local Weil map at a real place.** Let `σ` be the image
in the absolute Galois group of an element `w` of `W_K`. Then the local Weil map of `τ ∘ σ⁻¹` is the
conjugate of the local Weil map of `τ` by an element of `W_K` that has the same image `σ` as
`w`. -/
theorem exists_globalRealWeilMap_eq_conj {τ' : SeparableClosure K →+* ℂ}
    (hτ' : ComplexEmbedding.IsReal (τ'.comp (algebraMap K (SeparableClosure K))))
    (w : GlobalWeilGroup K) (hw : τ.comp ((globalWeilToAbsolute K w).symm :
      SeparableClosure K →+* SeparableClosure K) = τ') :
    ∃ w', globalWeilToAbsolute K w' = globalWeilToAbsolute K w ∧
      ∀ x, globalRealWeilMap hτ' x = w' * globalRealWeilMap hτ x * w'⁻¹ := by
  let φ : WeilGroupReal →* GlobalWeilGroup K :=
    (MulAut.conj w⁻¹).toMonoidHom.comp (globalRealWeilMap hτ' : WeilGroupReal →* _)
  have hφ (x : WeilGroupReal) : φ x = w⁻¹ * globalRealWeilMap hτ' x * w := by simp [φ]
  obtain ⟨u, hu, h⟩ := exists_eq_conj_globalRealWeilMap hτ (φ := φ) fun z ↦ by
    rw [hφ, globalRealWeilMap_includeComplex, ← hw, ← mul_globalComplexWeilMap_mul_inv]
    group
  refine ⟨w * u, by rw [map_mul, hu, mul_one], fun x ↦ ?_⟩
  calc globalRealWeilMap hτ' x = w * (w⁻¹ * globalRealWeilMap hτ' x * w) * w⁻¹ := by group
    _ = w * u * globalRealWeilMap hτ x * (w * u)⁻¹ := by rw [← hφ, h]; group

/-- **Reciprocity at a real place** `v` of `K`: for every finite Galois extension `L/K` the
composite `W_ℝ → W_K → W_{L/K} → C_K` is the inverse of the norm `W_ℝ → ℝˣ`, which induces the
inverse of the arithmetic local Artin map of `ℝ`, followed by the inclusion of `ℝˣ` in `C_K` at
`v`. -/
theorem _root_.AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative_globalRealWeilMap
    {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (x : WeilGroupReal) :
    relativeGlobalWeilToIdeleClass K L (ι.globalWeilToRelative (globalRealWeilMap hτ x)) =
      realIdeleClassMap (mk (τ.comp (algebraMap K (SeparableClosure K))))
        (WeilGroupReal.norm x)⁻¹ := by
  obtain ⟨c, hc⟩ := ι.exists_globalWeilToRelative_globalRealWeilMap_eq_conj hτ
  rw [hc, map_mul, map_mul, map_inv, mul_inv_cancel_comm (G := IdeleClassGroup (𝓞 K) K),
    relativeGlobalWeilToIdeleClass_relativeRealWeilMap, RingHom.comp_assoc, AlgHom.comp_algebraMap]

end Real

end TauCeti.ClassFieldTheory
