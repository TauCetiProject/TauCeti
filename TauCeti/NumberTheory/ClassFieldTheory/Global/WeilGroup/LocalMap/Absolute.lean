/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Relative
import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IdentityComponent
import TauCeti.NumberTheory.LocalField.DenseSubfield

/-!
# The local Weil maps of the global Weil group

Let `K` be a number field and `v` a finite place of `K`. An embedding `j : Kˢ → (K_v)ˢ` over `K`
chooses a place above `v` in every finite Galois extension of `K` in `Kˢ`. This file constructs the
**local Weil map** of `j`, a continuous homomorphism

`j.localWeilMap : W_{K_v} → W_K`

from the Weil group of the completion to the global Weil group. It is characterized by its
composites with the projections `W_K → W_{L/K}`: for a finite Galois extension `L/K` with an
embedding `ι : L → Kˢ`, the composite is a local Weil map in the sense of `IsLocalWeilMap`, for the
place `w ∣ v` and the embedding `L_w → (K_v)ˢ` that extend `j ∘ ι`. These composites are compatible
with the transition maps up to conjugation, so the universal property of `W_K` provides the map. It
also provides the uniqueness up to conjugation by an element of `W_K` with trivial image in the
absolute Galois group.

The square with the maps to the absolute Galois groups

```text
W_{K_v} → Gal((K_v)ˢ/K_v)
   ↓            ↓
  W_K   →   Gal(Kˢ/K)
```

commutes. For every finite Galois extension `L/K` in `Kˢ`, the composite
`W_{K_v} → W_K → W_{L/K} → C_K` sends a representative of the Artin symbol of `x ∈ K_vˣ` to the
class of the idele with component `x` at `v` and `1` elsewhere. The Artin maps are normalized
arithmetically: uniformizers correspond to arithmetic Frobenius lifts.

## Main definitions

* `AlgHom.localWeilMap j`: the local Weil map `W_{K_v} → W_K`.

## Main results

* `AlgHom.isLocalWeilMap_globalWeilToRelative_comp_localWeilMap`: its composites with the
  projections `W_K → W_{L/K}` are local Weil maps.
* `AlgHom.exists_eq_conj_localWeilMap`: uniqueness up to conjugation.
* `AlgHom.globalWeilToAbsolute_localWeilMap`: compatibility with the maps to the absolute Galois
  groups.
* `AlgHom.localWeilMap_injective`: the local Weil maps are injective.
* `AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative_localWeilMap`: compatibility with the
  maps `W_{L/K} → C_K` to the idele class group of `K`.
* `AlgHom.exists_localWeilMap_eq_conj`: if the embeddings `j` and `j'` differ by the image of an
  element of `W_K`, their local Weil maps are conjugate.
* `AlgHom.exists_forall_localWeilMap_eq_conj`: the local Weil maps of any two embeddings are
  conjugate.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GroupExtension
open scoped AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} [w.asIdeal.LiesOver v.asIdeal]
  {κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
  (j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-! ### The construction -/

/-- The embedding `j ∘ ι` of `L` extends to a completion `L_w`, for a place `w` above `v`. -/
private theorem exists_forall_apply_algebraMap_eq (ι : L →ₐ[K] SeparableClosure K) :
    ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal)
      (κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)),
      ∀ x : L, κ (algebraMap L _ x) = j (ι x) :=
  (exists_algHom_adicCompletion_eq L v (j.comp ι)).imp fun _ ↦ .imp fun _ ↦ .imp fun _ h x ↦
    (h x).symm

private theorem exists_localWeilMap :
    ∃ φ : WeilGroup (v.adicCompletion K) →ₜ* GlobalWeilGroup K,
      ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
        ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal)
          (κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)),
          (∀ x : L, κ (algebraMap L _ x) = j x) ∧
            IsLocalWeilMap κ ((L.toIntermediateField.val.globalWeilToRelative : _ →* _).comp
              (φ : _ →* GlobalWeilGroup K)) := by
  choose w hw κ hκ using fun L : FiniteGaloisIntermediateField K (SeparableClosure K) ↦
    exists_forall_apply_algebraMap_eq j L.toIntermediateField.val
  choose f hf using fun L ↦ (κ L).exists_isLocalWeilMap
  obtain ⟨φ, hφ⟩ := exists_forall_isKerConj_globalWeilToRelative
    (fun L ↦ ⟨f L, (hf L).continuous⟩) fun L M h ↦
      GroupExtension.isKerConj_iff.2 <| (hf L).exists_eq_conj <|
      (hf M).algHom_transition (IntermediateField.inclusion h) fun x ↦
        (hκ L x).trans (hκ M (IntermediateField.inclusion h x)).symm
  refine ⟨φ, fun L ↦ ⟨w L, hw L, κ L, hκ L, ?_⟩⟩
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 (hφ L)
  exact (hf L).of_eq_conj hc

/-- The **local Weil map** `W_{K_v} → W_K` of an embedding `j : Kˢ → (K_v)ˢ` over `K`, for a finite
place `v` of the number field `K`. It is a continuous homomorphism whose composites with the
projections `W_K → W_{L/K}` are local Weil maps
(`AlgHom.isLocalWeilMap_globalWeilToRelative_comp_localWeilMap`). It is a choice, unique up to
conjugation by an element of `W_K` with trivial image in the absolute Galois group
(`AlgHom.exists_eq_conj_localWeilMap`). -/
def _root_.AlgHom.localWeilMap : WeilGroup (v.adicCompletion K) →ₜ* GlobalWeilGroup K :=
  (exists_localWeilMap j).choose

/-- **The projections of the local Weil map are local Weil maps.** Let `L/K` be a finite Galois
extension with an embedding `ι : L → Kˢ`, let `w` be a place of `L` above `v`, and let `κ` be an
embedding of `L_w` in `(K_v)ˢ` that agrees with `j ∘ ι` on `L`. Then the composite
`W_{K_v} → W_K → W_{L/K}` is a local Weil map for `κ`. -/
theorem _root_.AlgHom.isLocalWeilMap_globalWeilToRelative_comp_localWeilMap [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (hκ : ∀ x : L, κ (algebraMap L _ x) = j (ι x)) :
    IsLocalWeilMap κ ((ι.globalWeilToRelative : _ →* _).comp
      (j.localWeilMap : _ →* GlobalWeilGroup K)) := by
  -- Compare with the image `F` of `ι`, for which this holds by construction.
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois K ι.fieldRange := .of_algEquiv ι.equivFieldRange
  obtain ⟨F, hF⟩ : ∃ F : FiniteGaloisIntermediateField K (SeparableClosure K),
      F.toIntermediateField = ι.fieldRange := ⟨{ ι.fieldRange with }, rfl⟩
  obtain ⟨w', _, κ', hκ', h⟩ := (exists_localWeilMap j).choose_spec F
  rw [← AlgHom.localWeilMap] at h
  let k : L →ₐ[K] F := (IntermediateField.inclusion hF.ge).comp ι.equivFieldRange.toAlgHom
  -- An inclusion of intermediate fields and `equivFieldRange` keep the underlying element.
  have hk : F.toIntermediateField.val.comp k = ι := AlgHom.ext fun _ ↦ rfl
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 <|
    AlgHom.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative F.toIntermediateField.val k
  rw [hk] at hc
  refine (h.algHom_transition k (κ' := κ) fun x ↦ (hκ x).trans (hκ' (k x)).symm).of_eq_conj
    (c := c⁻¹) fun g ↦ ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, hc, map_inv]
  group

/-- **The local Weil map is unique up to conjugation.** Let `φ : W_{K_v} → W_K` be a homomorphism
such that for every finite Galois extension `L/K` in `Kˢ` the composite `W_{K_v} → W_K → W_{L/K}` is
a local Weil map, for some extension of `j` to a completion `L_w`. Then `φ` is conjugate to
`j.localWeilMap` by an element of `W_K` with trivial image in the absolute Galois group. -/
theorem _root_.AlgHom.exists_eq_conj_localWeilMap
    {φ : WeilGroup (v.adicCompletion K) →* GlobalWeilGroup K}
    (hφ : ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal)
        (κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)),
        (∀ x : L, κ (algebraMap L _ x) = j x) ∧
          IsLocalWeilMap κ ((L.toIntermediateField.val.globalWeilToRelative : _ →* _).comp φ)) :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ g, φ g = z * j.localWeilMap g * z⁻¹ :=
  exists_eq_conj_of_forall_isKerConj_globalWeilToRelative fun L ↦ by
    obtain ⟨w, _, κ, hκ, h⟩ := hφ L
    exact GroupExtension.isKerConj_iff.2 <|
      (AlgHom.isLocalWeilMap_globalWeilToRelative_comp_localWeilMap j _ hκ).exists_eq_conj h

/-! ### Compatibility with the Galois groups and with the idele class group -/

/-- Let `κ` be an embedding of `L_w` in `(K_v)ˢ` that agrees with `j ∘ ι` on `L`. The image in
`Gal(L/K)` of the value at `g` of a local Weil map for `κ` is the restriction along `ι` of the
image of `g` in `Gal(Kˢ/K)`. -/
theorem IsLocalWeilMap.rightHom_apply_eq_restrictNormalHom [IsGalois K L]
    {φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L} (h : IsLocalWeilMap κ φ)
    (ι : L →ₐ[K] SeparableClosure K) (hκ : ∀ x : L, κ (algebraMap L _ x) = j (ι x))
    (g : WeilGroup (v.adicCompletion K)) :
    (relativeGlobalWeilExtension K L).rightHom (φ g) = ι.restrictNormalHom
      (absoluteGaloisGroupMap j (absoluteGaloisGroupRestrictEquiv _ (weilToAbsolute _ g))) := by
  rw [h.rightHom_apply, weilRestrict_apply, eq_comm, AlgHom.restrictNormalHom_eq_iff]
  exact fun x ↦ (ι.apply_restrictNormalHom_eq_absoluteGaloisGroupMap (fun x ↦ (hκ x).symm) _ x).symm

/-- **The local Weil map lies over the map of absolute Galois groups** that restricts automorphisms
of `(K_v)ˢ` to `Kˢ` along `j`. -/
@[simp]
theorem _root_.AlgHom.globalWeilToAbsolute_localWeilMap (g : WeilGroup (v.adicCompletion K)) :
    globalWeilToAbsolute K (j.localWeilMap g) =
      absoluteGaloisGroupMap j (absoluteGaloisGroupRestrictEquiv _ (weilToAbsolute _ g)) := by
  refine (globalWeilToAbsolute_eq_iff K).2 fun L ↦ ?_
  obtain ⟨w, _, κ, hκ⟩ := exists_forall_apply_algebraMap_eq j L.toIntermediateField.val
  exact (AlgHom.isLocalWeilMap_globalWeilToRelative_comp_localWeilMap j _
    hκ).rightHom_apply_eq_restrictNormalHom j _ hκ g

/-- **The local Weil map `W_{K_v} → W_K` is injective**, for a finite place `v` of `K` and every
embedding of separable closures. -/
theorem _root_.AlgHom.localWeilMap_injective : Function.Injective j.localWeilMap := by
  -- The embedding of `Kˢ` in an algebraic closure of `K_v` given by `j`.
  let i : SeparableClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) :=
    ((separableClosure (v.adicCompletion K)
      (AlgebraicClosure (v.adicCompletion K))).val.restrictScalars K).comp j
  have h (τ : Field.absoluteGaloisGroup (v.adicCompletion K)) :
      absoluteGaloisGroupMap j (absoluteGaloisGroupRestrictEquiv _ τ) =
        i.restrictAbsoluteGaloisGroup τ := by
    refine ((AlgHom.restrictAbsoluteGaloisGroup_eq_iff i).2 fun x ↦ ?_).symm
    simp only [i, AlgHom.comp_apply, AlgHom.restrictScalars_apply, IntermediateField.coe_val,
      absoluteGaloisGroupMap_commutes, Field.absoluteGaloisGroup.toRingEquiv_apply]
    -- `toAlgEquiv` is the identity, between two definitionally equal types.
    exact coe_absoluteGaloisGroupRestrictEquiv_apply _ _ _
  intro g g' hg
  refine injective_weilToAbsolute _ <|
    i.injective_restrictAbsoluteGaloisGroup_of_denseRange (v.denseRange_algebraMap K) ?_
  rw [← h, ← h, ← j.globalWeilToAbsolute_localWeilMap, ← j.globalWeilToAbsolute_localWeilMap, hg]

/-- **The local Weil map is compatible with the reciprocity maps.** If `g ∈ W_{K_v}` represents the
Artin symbol of `x ∈ K_vˣ`, then the image of `j.localWeilMap g` under `W_K → W_{L/K} → C_K` is the
class of the idele with component `x` at `v` and `1` elsewhere, for every finite Galois extension
`L/K` in `Kˢ`. -/
theorem _root_.AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative_localWeilMap
    [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    {g : WeilGroup (v.adicCompletion K)} {x : (v.adicCompletion K)ˣ}
    (hg : (g : TopologicalAbelianization (WeilGroup (v.adicCompletion K))) = weilArtinMap _ x) :
    relativeGlobalWeilToIdeleClass K L (ι.globalWeilToRelative (j.localWeilMap g)) =
      IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x := by
  obtain ⟨w, _, κ, hκ⟩ := exists_forall_apply_algebraMap_eq j ι
  exact (AlgHom.isLocalWeilMap_globalWeilToRelative_comp_localWeilMap j ι
    hκ).relativeGlobalWeilToIdeleClass_apply hg

/-! ### Change of the embedding -/

variable {j}

/-- **Changing the embedding by an element of `W_K` conjugates the local Weil map.** Let `j` and
`j'` be embeddings of `Kˢ` in `(K_v)ˢ` with `j = j' ∘ σ`, for `σ` the image in the absolute Galois
group of an element `z` of `W_K`. Then `j'.localWeilMap` is the conjugate of `j.localWeilMap` by an
element of `W_K` that has the same image `σ` as `z`. -/
theorem _root_.AlgHom.exists_localWeilMap_eq_conj
    {j' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)}
    (z : GlobalWeilGroup K) (hz : ∀ x, j' (globalWeilToAbsolute K z x) = j x) :
    ∃ z' : GlobalWeilGroup K, globalWeilToAbsolute K z' = globalWeilToAbsolute K z ∧
      ∀ g, j'.localWeilMap g = z' * j.localWeilMap g * z'⁻¹ := by
  obtain ⟨y, hy, h⟩ := j'.exists_eq_conj_localWeilMap
    (φ := (MulAut.conj z).toMonoidHom.comp (j.localWeilMap : _ →* GlobalWeilGroup K)) fun L ↦ by
      let ι := L.toIntermediateField.val
      obtain ⟨w, _, κ, hκ⟩ := exists_forall_apply_algebraMap_eq j ι
      obtain ⟨w', hw', κ', hκ'⟩ := exists_forall_apply_algebraMap_eq j' ι
      refine ⟨w', hw', κ', hκ', ?_⟩
      -- The projection to `W_{L/K}` of the conjugate by `z` is the conjugate by the projection.
      convert (AlgHom.isLocalWeilMap_globalWeilToRelative_comp_localWeilMap j ι hκ).conj
        (κ' := κ') (ι.globalWeilToRelative z)
        fun x ↦ by
          rw [AlgHom.rightHom_globalWeilToRelative, hκ', AlgHom.restrictNormalHom_commutes, hz, hκ]
        using 1
      ext g
      simp [ι]
  refine ⟨y⁻¹ * z, by simp [hy], fun g ↦ ?_⟩
  have hg : z * j.localWeilMap g * z⁻¹ = y * j'.localWeilMap g * y⁻¹ := by
    simpa using h g
  rw [eq_inv_mul_of_mul_eq (eq_mul_inv_of_mul_eq hg.symm)]
  group

/-- **The local Weil maps of any two embeddings are conjugate.** For all embeddings `j` and `j'` of
`Kˢ` in `(K_v)ˢ` there is an element `z` of `W_K` with image `σ` in the absolute Galois group, such
that `j = j' ∘ σ` and `j'.localWeilMap` is the conjugate of `j.localWeilMap` by `z`. So the
restriction of a homomorphism `W_K → H` to the place `v` is well defined up to conjugation. -/
theorem _root_.AlgHom.exists_forall_localWeilMap_eq_conj
    (j j' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    ∃ z : GlobalWeilGroup K, (∀ x, j' (globalWeilToAbsolute K z x) = j x) ∧
      ∀ g, j'.localWeilMap g = z * j.localWeilMap g * z⁻¹ := by
  obtain ⟨σ, rfl⟩ := j'.exists_comp_eq_of_normal j
  -- `W_K` maps onto the absolute Galois group.
  obtain ⟨y, rfl⟩ := globalWeilToAbsolute_surjective K σ
  have hy (x : SeparableClosure K) : j' (globalWeilToAbsolute K y x) =
      j'.comp (globalWeilToAbsolute K y : SeparableClosure K →ₐ[K] SeparableClosure K) x := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  obtain ⟨z, hz, h⟩ := AlgHom.exists_localWeilMap_eq_conj y hy
  exact ⟨z, fun x ↦ by rw [hz, hy], h⟩

end TauCeti.ClassFieldTheory
