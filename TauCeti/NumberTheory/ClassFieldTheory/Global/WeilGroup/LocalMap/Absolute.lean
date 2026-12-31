/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Relative

/-!
# The local Weil maps of the global Weil group

Let `K` be a number field and `v` a finite place of `K`. An embedding `j : Kˢ → (K_v)ˢ` over `K`
chooses a place above `v` in every finite Galois extension of `K` in `Kˢ`. This file constructs the
**local Weil map** of `j`, a continuous homomorphism

`localWeilMap j : W_{K_v} → W_K`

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
`W_{K_v} → W_K → W_{L/K} → C_K` sends a representative of the Artin symbol of `x ∈ K_vˣ` to the class
of the idele with component `x` at `v` and `1` elsewhere. The Artin maps are normalized
arithmetically: uniformizers correspond to arithmetic Frobenius lifts.

## Main definitions

* `TauCeti.ClassFieldTheory.localWeilMap j`: the local Weil map `W_{K_v} → W_K`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `isLocalWeilMap_localWeilMap`: its composites with the projections `W_K → W_{L/K}` are local Weil
  maps.
* `exists_eq_conj_localWeilMap`: uniqueness up to conjugation.
* `globalWeilToAbsolute_localWeilMap`: compatibility with the maps to the absolute Galois groups.
* `relativeGlobalWeilToIdeleClass_localWeilMap`: compatibility with the maps `W_{L/K} → C_K` to the
  idele class group of `K`.
* `exists_localWeilMap_eq_conj`: if the embeddings `j` and `j'` differ by the image of an element of
  `W_K`, their local Weil maps are conjugate.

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
  choose f hf using fun L ↦ exists_isLocalWeilMap (κ L)
  obtain ⟨φ, hφ⟩ := exists_forall_globalWeilToRelative_eq_conj
    (fun L ↦ ⟨f L, (hf L).continuous⟩) fun L M h ↦ (hf L).exists_eq_conj <|
      (hf M).algHom_transition (IntermediateField.inclusion h) fun x ↦
        (hκ L x).trans (hκ M (IntermediateField.inclusion h x)).symm
  refine ⟨φ, fun L ↦ ⟨w L, hw L, κ L, hκ L, ?_⟩⟩
  obtain ⟨c, hc⟩ := hφ L
  exact (hf L).of_eq_conj hc

/-- The **local Weil map** `W_{K_v} → W_K` of an embedding `j : Kˢ → (K_v)ˢ` over `K`, for a finite
place `v` of the number field `K`. It is a continuous homomorphism whose composites with the
projections `W_K → W_{L/K}` are local Weil maps (`isLocalWeilMap_localWeilMap`). It is a choice,
unique up to conjugation by an element of `W_K` with trivial image in the absolute Galois group
(`exists_eq_conj_localWeilMap`). -/
def localWeilMap : WeilGroup (v.adicCompletion K) →ₜ* GlobalWeilGroup K :=
  (exists_localWeilMap j).choose

/-- **The projections of the local Weil map are local Weil maps.** Let `L/K` be a finite Galois
extension with an embedding `ι : L → Kˢ`, let `w` be a place of `L` above `v`, and let `κ` be an
embedding of `L_w` in `(K_v)ˢ` that agrees with `j ∘ ι` on `L`. Then the composite
`W_{K_v} → W_K → W_{L/K}` is a local Weil map for `κ`. -/
theorem isLocalWeilMap_localWeilMap [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    (hκ : ∀ x : L, κ (algebraMap L _ x) = j (ι x)) :
    IsLocalWeilMap κ ((ι.globalWeilToRelative : _ →* _).comp
      (localWeilMap j : _ →* GlobalWeilGroup K)) := by
  -- Compare with the image `F` of `ι`, for which this holds by construction.
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois K ι.fieldRange := .of_algEquiv ι.equivFieldRange
  obtain ⟨F, hF⟩ : ∃ F : FiniteGaloisIntermediateField K (SeparableClosure K),
      F.toIntermediateField = ι.fieldRange := ⟨{ ι.fieldRange with }, rfl⟩
  obtain ⟨w', _, κ', hκ', h⟩ := (exists_localWeilMap j).choose_spec F
  let k : L →ₐ[K] F := (IntermediateField.inclusion hF.ge).comp ι.equivFieldRange.toAlgHom
  -- An inclusion of intermediate fields and `equivFieldRange` keep the underlying element.
  have hk : F.toIntermediateField.val.comp k = ι := AlgHom.ext fun _ ↦ rfl
  obtain ⟨c, hc⟩ := AlgHom.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj
    F.toIntermediateField.val k
  rw [hk] at hc
  refine (h.algHom_transition k (κ' := κ) fun x ↦ (hκ x).trans (hκ' (k x)).symm).of_eq_conj
    (c := c⁻¹) fun g ↦ ?_
  rw [map_inv, inv_inv, ← mul_inv_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, inv_inv, ← mul_assoc]
  exact (hc (localWeilMap j g)).symm

/-- **The local Weil map is unique up to conjugation.** Let `φ : W_{K_v} → W_K` be a homomorphism
such that for every finite Galois extension `L/K` in `Kˢ` the composite `W_{K_v} → W_K → W_{L/K}` is
a local Weil map, for some extension of `j` to a completion `L_w`. Then `φ` is conjugate to
`localWeilMap j` by an element of `W_K` with trivial image in the absolute Galois group. -/
theorem exists_eq_conj_localWeilMap {φ : WeilGroup (v.adicCompletion K) →* GlobalWeilGroup K}
    (hφ : ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal)
        (κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)),
        (∀ x : L, κ (algebraMap L _ x) = j x) ∧
          IsLocalWeilMap κ ((L.toIntermediateField.val.globalWeilToRelative : _ →* _).comp φ)) :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ g, φ g = z * localWeilMap j g * z⁻¹ :=
  exists_eq_conj_of_forall_globalWeilToRelative_eq_conj fun L ↦ by
    obtain ⟨w, _, κ, hκ, h⟩ := hφ L
    exact (isLocalWeilMap_localWeilMap j L.toIntermediateField.val hκ).exists_eq_conj h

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
  refine (h.rightHom_apply g).trans (AlgEquiv.ext fun x ↦ ι.injective (j.injective
    (?_ : j (ι _) = j (ι _))))
  rw [AlgHom.restrictNormalHom_commutes, absoluteGaloisGroupMap_commutes, ← hκ, ← hκ,
    ← weilRestrict_commutes]
  exact congrArg κ (AlgEquiv.restrictNormal_commutes _ L x)

/-- **The local Weil map lies over the map of absolute Galois groups** that restricts automorphisms
of `(K_v)ˢ` to `Kˢ` along `j`. -/
@[simp]
theorem globalWeilToAbsolute_localWeilMap (g : WeilGroup (v.adicCompletion K)) :
    globalWeilToAbsolute K (localWeilMap j g) =
      absoluteGaloisGroupMap j (absoluteGaloisGroupRestrictEquiv _ (weilToAbsolute _ g)) := by
  refine (globalWeilToAbsolute_eq_iff K).2 fun L ↦ ?_
  obtain ⟨w, _, κ, hκ⟩ := exists_forall_apply_algebraMap_eq j L.toIntermediateField.val
  exact (isLocalWeilMap_localWeilMap j _ hκ).rightHom_apply_eq_restrictNormalHom j _ hκ g

/-- **The local Weil map is compatible with the reciprocity maps.** If `g ∈ W_{K_v}` represents the
Artin symbol of `x ∈ K_vˣ`, then the image of `localWeilMap j g` under `W_K → W_{L/K} → C_K` is the
class of the idele with component `x` at `v` and `1` elsewhere, for every finite Galois extension
`L/K` in `Kˢ`. -/
theorem relativeGlobalWeilToIdeleClass_localWeilMap [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    {g : WeilGroup (v.adicCompletion K)} {x : (v.adicCompletion K)ˣ}
    (hg : (g : TopologicalAbelianization (WeilGroup (v.adicCompletion K))) = weilArtinMap _ x) :
    relativeGlobalWeilToIdeleClass K L (ι.globalWeilToRelative (localWeilMap j g)) =
      IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x := by
  obtain ⟨w, _, κ, hκ⟩ := exists_forall_apply_algebraMap_eq j ι
  exact (isLocalWeilMap_localWeilMap j ι hκ).relativeGlobalWeilToIdeleClass_apply hg

/-! ### Change of the embedding -/

variable {j}

/-- **Changing the embedding by an element of `W_K` conjugates the local Weil map.** Let `j` and `j'`
be embeddings of `Kˢ` in `(K_v)ˢ` with `j = j' ∘ σ`, for `σ` the image in the absolute Galois group
of an element `z` of `W_K`. Then `localWeilMap j'` is the conjugate of `localWeilMap j` by an element
of `W_K` that has the same image `σ` as `z`. -/
theorem exists_localWeilMap_eq_conj
    {j' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)}
    (z : GlobalWeilGroup K) (hz : ∀ x, j' (globalWeilToAbsolute K z x) = j x) :
    ∃ z' : GlobalWeilGroup K, globalWeilToAbsolute K z' = globalWeilToAbsolute K z ∧
      ∀ g, localWeilMap j' g = z' * localWeilMap j g * z'⁻¹ := by
  obtain ⟨y, hy, h⟩ := exists_eq_conj_localWeilMap j'
    (φ := (MulAut.conj z).toMonoidHom.comp (localWeilMap j : _ →* GlobalWeilGroup K)) fun L ↦ by
      let ι := L.toIntermediateField.val
      obtain ⟨w, _, κ, hκ⟩ := exists_forall_apply_algebraMap_eq j ι
      obtain ⟨w', hw', κ', hκ'⟩ := exists_forall_apply_algebraMap_eq j' ι
      refine ⟨w', hw', κ', hκ', ?_⟩
      -- The projection to `W_{L/K}` of the conjugate by `z` is the conjugate by the projection.
      convert (isLocalWeilMap_localWeilMap j ι hκ).conj (κ' := κ') (ι.globalWeilToRelative z)
        fun x ↦ by
          rw [AlgHom.rightHom_globalWeilToRelative, hκ', AlgHom.restrictNormalHom_commutes, hz, hκ]
        using 1
      ext g
      simp [ι]
  refine ⟨y⁻¹ * z, by simp [hy], fun g ↦ ?_⟩
  have hg : z * localWeilMap j g * z⁻¹ = y * localWeilMap j' g * y⁻¹ := by
    simpa using h g
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc y⁻¹, mul_assoc y⁻¹, hg]
  group

end TauCeti.ClassFieldTheory
