/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RingTheory.Valuation.Center
public import Mathlib.RingTheory.Unramified.Locus
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.Unramified

/-!
# The Galois group of a CM field inside that of its maximal real subfield

Let `K` be a CM field, `K⁺` its maximal real subfield and `Ω` a field extension of `K`. Restriction
of scalars embeds `Gal(Ω/K)` in `Gal(Ω/K⁺)`; its image is the subgroup fixing `K`
(`TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup`).

In any tower `F ⊆ E ⊆ Ω` with `E/F` finite this image is open
(`AlgEquiv.isOpen_range_restrictScalarsHom`), and restriction of scalars is an open embedding
(`AlgEquiv.isOpenEmbedding_restrictScalarsHom`), with no algebraicity assumed on `Ω`.

For the CM field `K`, the image has index `2` when `Ω/K⁺` is normal
(`NumberField.IsCMField.index_range_restrictScalarsHom_eq_two`). An automorphism of `Ω/K⁺`
outside it acts on `K` as complex conjugation
(`NumberField.IsCMField.apply_algebraMap_of_notMem_range_restrictScalarsHom`). As `K` is totally
complex, no complex conjugation of `Ω` lies in it
(`NumberField.IsCMField.notMem_range_restrictScalarsHom_of_isConj`), while at a place of `Ω` centred
at a prime of `𝓞 K` at which `K/K⁺` is unramified, the inertia group over `K⁺` lies in it
(`NumberField.IsCMField.inertiaSubgroup_le_range_restrictScalarsHom`).

Fix a complex conjugation `c` of `Ω` over `K⁺`, that is `ι ∘ c = conj ∘ ι` for an embedding
`ι : Ω →+* ℂ`. Then `Gal(Ω/K⁺)` is the union of `Gal(Ω/K)` and `Gal(Ω/K) c`, and the **lift along
`c`** (`NumberField.IsCMField.liftOfIsConj`) sends `g` and `g c` to `g ∈ Gal(Ω/K)`. It is a
continuous left inverse of restriction of scalars (`NumberField.IsCMField.continuous_liftOfIsConj`,
`NumberField.IsCMField.liftOfIsConj_restrictScalarsHom`), multiplicative on `Gal(Ω/K)`
(`NumberField.IsCMField.liftOfIsConj_mul_of_forall`), and multiplicative up to conjugating the
second factor by `c` on the other coset (`NumberField.IsCMField.liftOfIsConj_mul_of_not`); the
conjugation by `c` is `NumberField.IsCMField.conjOfIsConj`, Tau Ceti's `RingEquiv.algAutCongr`
along `c` and the complex conjugation of `K`.

## Provenance

Adapted from the folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache
2.0, descended from https://github.com/lsernau/grh-lean), file
`src/New/Congruences/FirstOrder/KummerMaps.lean` (`New.Selmer.isOpenEmbedding_toGalPlus`,
`New.Selmer.index_range_toGalPlus`, `New.Selmer.notMem_range_toGalPlus`,
`New.Selmer.inertiaGroup_le_range_toGalPlus`, `New.Selmer.ofGalPlus`,
`New.Selmer.ofGalPlus_toGalPlus`, `New.Selmer.continuous_ofGalPlus`,
`New.Selmer.ofGalPlus_mul_eq_or`). There `Ω` is the algebraic closure of `ℚ` and `K`
contains a primitive `5040`-th root of unity, with one fixed complex conjugation; here `Ω` is any
extension of `K`, the lift is taken along any complex conjugation `c`, the complex
conjugations are Mathlib's `NumberField.ComplexEmbedding.IsConj`, and the inertia statement is made
at each place at which `K/K⁺` is unramified (`Algebra.IsUnramifiedAt`), which holds at every prime
when `K` contains primitive fourth and seventh roots of unity
(`NumberField.IsCMField.isUnramifiedAt_of_isPrimitiveRoot`).
-/

public noncomputable section


namespace AlgEquiv

variable (F E Ω : Type*) [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]

/-- In a tower `F ⊆ E ⊆ Ω` with `E/F` finite, the image of `Gal(Ω/E)` in `Gal(Ω/F)` is open. -/
theorem isOpen_range_restrictScalarsHom [FiniteDimensional F E] :
    IsOpen ((AlgEquiv.restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range : Set Gal(Ω/F)) := by
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup,
    ← TauCeti.stabilizer_toAlgHom_eq_embeddingSubgroup]
  exact AlgHom.stabilizer_isOpen _

/-- In a tower `F ⊆ E ⊆ Ω` with `E/F` finite, restriction of scalars is an open embedding of
`Gal(Ω/E)` in `Gal(Ω/F)`; `Ω` may be transcendental over `E`. -/
theorem isOpenEmbedding_restrictScalarsHom [FiniteDimensional F E] :
    Topology.IsOpenEmbedding (AlgEquiv.restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)) := by
  refine ⟨⟨IsTopologicalGroup.isInducing_iff_nhds_one.2 (le_antisymm
    ((continuous_restrictScalarsHom F E Ω).tendsto' 1 1 (map_one _)).le_comap fun s hs ↦ ?_),
    AlgEquiv.restrictScalarsHom_injective F⟩, by
      simpa [← MonoidHom.coe_range] using isOpen_range_restrictScalarsHom F E Ω⟩
  -- a basic neighbourhood fixes a subextension `L` finite over `E`, hence over `F`
  obtain ⟨L, hL, hLs⟩ := (krullTopology_mem_nhds_one_iff E Ω s).1 hs
  have : FiniteDimensional E L := hL
  have hev := AlgEquiv.eventually_fix_algebraMap_of_finite (M := F) (K := E) (F := L) (E := Ω)
    fun y ↦ isIntegral_trans (R := F) _
      ((IsIntegral.of_finite E y).map (IsScalarTower.toAlgHom E L Ω))
  refine Filter.mem_comap.2 ⟨_, hev, fun g hg ↦ hLs ?_⟩
  refine (IntermediateField.mem_fixingSubgroup_iff L g).2 fun x hx ↦ ?_
  simpa using hg g
    (fun z ↦ by rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.coe_restrictScalars]) ⟨x, hx⟩

end AlgEquiv

namespace NumberField.IsCMField

variable {K Ω : Type*} [Field K] [NumberField K] [IsCMField K] [Field Ω] [Algebra K Ω]

variable (K Ω) in
/-- For `Ω` normal over `K⁺`, the image of `Gal(Ω/K)` in `Gal(Ω/K⁺)` has index `2`. -/
theorem index_range_restrictScalarsHom_eq_two [Normal (maximalRealSubfield K) Ω] :
    (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
      Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range.index = 2 := by
  rw [AlgEquiv.index_range_restrictScalarsHom, Algebra.IsQuadraticExtension.finrank_eq_two]

/-- An automorphism of `Ω/K⁺` that does not come from `Gal(Ω/K)` acts on `K` as complex
conjugation. -/
theorem apply_algebraMap_of_notMem_range_restrictScalarsHom
    {σ : Gal(Ω/maximalRealSubfield K)}
    (hσ : σ ∉ (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
      Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range) (x : K) :
    σ (algebraMap K Ω x) = algebraMap K Ω (complexConj K x) := by
  rw [AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one] at hσ
  rw [← AlgEquiv.restrictNormal_commutes σ K x, (eq_one_or_eq_complexConj _).resolve_left hσ]

/-- A complex conjugation of `Ω` over `K⁺` does not come from `Gal(Ω/K)`, as `K` is totally
complex. -/
theorem notMem_range_restrictScalarsHom_of_isConj {ι : Ω →+* ℂ}
    {c : Gal(Ω/maximalRealSubfield K)} (hc : ComplexEmbedding.IsConj ι c) :
    c ∉ (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
      Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range := by
  rintro ⟨τ, rfl⟩
  -- `τ` and its restriction of scalars are the same ring automorphism of `Ω`
  have hτ : ComplexEmbedding.IsConj ι τ := hc
  exact (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
    (InfinitePlace.isReal_mk_iff.2 hτ.isReal_comp)

/-- **`Gal(Ω/K)` contains the inertia where `K/K⁺` is unramified.** At a place `A` of `Ω` centred at
a prime `w` of `𝓞 K` at which `K/K⁺` is unramified, the inertia group of `A` over `K⁺` lies in the
image of `Gal(Ω/K)`. -/
theorem inertiaSubgroup_le_range_restrictScalarsHom {A : ValuationSubring Ω} {w : Ideal (𝓞 K)}
    [w.IsPrime] (hA : A.IsCenteredAt w)
    (hw : Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield K)) w) :
    (A.inertiaSubgroup (maximalRealSubfield K)).map
        (A.decompositionSubgroup (maximalRealSubfield K)).subtype ≤
      (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
        Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range := by
  rintro _ ⟨g, hg, rfl⟩
  by_contra hσ
  obtain ⟨x, hx⟩ := (isUnramifiedAt_iff_exists_sub_notMem w).1 hw
  have h := (ValuationSubring.mem_inertiaSubgroup_iff_sub_mem_maximalIdeal A g).1 hg
    ⟨_, hA.algebraMap_mem x⟩
  refine hx ((hA.algebraMap_mem_nonunits_iff _).1 ?_)
  have hc : (g : Gal(Ω/maximalRealSubfield K)) (algebraMap K Ω (algebraMap (𝓞 K) K x)) =
      algebraMap K Ω (complexConj K (algebraMap (𝓞 K) K x)) :=
    apply_algebraMap_of_notMem_range_restrictScalarsHom hσ _
  rw [← ValuationSubring.coe_mem_nonunits_iff] at h
  simpa [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, hc, coe_ringOfIntegersComplexConj,
    RingOfIntegers.coe_eq_algebraMap] using h

/-! ### The lift along a complex conjugation -/

variable {ι : Ω →+* ℂ} {c : Gal(Ω/maximalRealSubfield K)}

/-- A complex conjugation of `Ω` over `K⁺` acts on `K` as complex conjugation. -/
theorem apply_algebraMap_of_isConj (hc : ComplexEmbedding.IsConj ι c) (x : K) :
    c (algebraMap K Ω x) = algebraMap K Ω (complexConj K x) :=
  apply_algebraMap_of_notMem_range_restrictScalarsHom
    (notMem_range_restrictScalarsHom_of_isConj hc) x

/-- An automorphism `σ` of `Ω/K⁺` either fixes `K`, or `σ c` does, for a complex conjugation `c`. -/
theorem apply_mul_algebraMap_of_isConj (hc : ComplexEmbedding.IsConj ι c)
    {σ : Gal(Ω/maximalRealSubfield K)} (hσ : ¬∀ x : K, σ (algebraMap K Ω x) = algebraMap K Ω x)
    (x : K) : (σ * c) (algebraMap K Ω x) = algebraMap K Ω x := by
  have hσ' : σ ∉ (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
      Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range := by
    rwa [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.mem_embeddingSubgroup_iff]
  rw [AlgEquiv.mul_apply, apply_algebraMap_of_isConj hc,
    apply_algebraMap_of_notMem_range_restrictScalarsHom hσ', complexConj_apply_apply]

/-- An automorphism of `Ω/K⁺` fixes `K` exactly when its restriction to `K` is trivial. -/
theorem forall_apply_algebraMap_eq_iff (σ : Gal(Ω/maximalRealSubfield K)) :
    (∀ x : K, σ (algebraMap K Ω x) = algebraMap K Ω x) ↔
      AlgEquiv.restrictNormalHom (F := maximalRealSubfield K) (K₁ := Ω) K σ = 1 :=
  -- `restrictNormalHom` evaluates as `restrictNormal`
  (AlgEquiv.restrictNormal_eq_one_iff_algebraMap (maximalRealSubfield K) K Ω σ).symm

/-- **The automorphisms of `Ω/K⁺` fixing `K` form a subgroup of index at most `2`.** If `g` does not
fix `K`, then `g h` fixes `K` exactly when `h` does not. -/
theorem forall_mul_apply_iff_of_not {g h : Gal(Ω/maximalRealSubfield K)}
    (hg : ¬∀ x : K, g (algebraMap K Ω x) = algebraMap K Ω x) :
    (∀ x : K, (g * h) (algebraMap K Ω x) = algebraMap K Ω x) ↔
      ¬∀ x : K, h (algebraMap K Ω x) = algebraMap K Ω x := by
  rw [forall_apply_algebraMap_eq_iff] at hg ⊢
  rw [forall_apply_algebraMap_eq_iff, map_mul]
  have hc := (eq_one_or_eq_complexConj _).resolve_left hg
  rcases eq_one_or_eq_complexConj
    (AlgEquiv.restrictNormalHom (F := maximalRealSubfield K) (K₁ := Ω) K h) with hh | hh <;>
    simp [hc, hh, complexConj_ne_one, ← sq, ← orderOf_complexConj (K := K), pow_orderOf_eq_one]

/-- If `g` fixes `K`, then `g h` fixes `K` exactly when `h` does. -/
theorem forall_mul_apply_iff_of_forall {g h : Gal(Ω/maximalRealSubfield K)}
    (hg : ∀ x : K, g (algebraMap K Ω x) = algebraMap K Ω x) :
    (∀ x : K, (g * h) (algebraMap K Ω x) = algebraMap K Ω x) ↔
      ∀ x : K, h (algebraMap K Ω x) = algebraMap K Ω x := by
  rw [forall_apply_algebraMap_eq_iff] at hg
  rw [forall_apply_algebraMap_eq_iff, forall_apply_algebraMap_eq_iff, map_mul, hg, one_mul]

open Classical in
/-- **The lift along a complex conjugation `c`**: the element of `Gal(Ω/K)` acting as `σ` when `σ`
fixes `K`, and as `σ c` otherwise. -/
def liftOfIsConj (hc : ComplexEmbedding.IsConj ι c) (σ : Gal(Ω/maximalRealSubfield K)) :
    Gal(Ω/K) :=
  if h : ∀ x : K, σ (algebraMap K Ω x) = algebraMap K Ω x then .ofCommutes σ.toRingEquiv h
  else .ofCommutes (σ * c).toRingEquiv (apply_mul_algebraMap_of_isConj hc h)

variable (hc : ComplexEmbedding.IsConj ι c)
include hc

/-- The lift of an automorphism fixing `K` restricts to it. -/
theorem restrictScalarsHom_liftOfIsConj_of_forall {σ : Gal(Ω/maximalRealSubfield K)}
    (hσ : ∀ x : K, σ (algebraMap K Ω x) = algebraMap K Ω x) :
    AlgEquiv.restrictScalarsHom (maximalRealSubfield K) (liftOfIsConj hc σ) = σ := by
  rw [liftOfIsConj, dite_eq_left_of_eq_true (eq_true hσ)]
  -- `ofCommutes` keeps the underlying ring automorphism
  rfl

/-- The lift of an automorphism not fixing `K` restricts to `σ c`. -/
theorem restrictScalarsHom_liftOfIsConj_of_not {σ : Gal(Ω/maximalRealSubfield K)}
    (hσ : ¬∀ x : K, σ (algebraMap K Ω x) = algebraMap K Ω x) :
    AlgEquiv.restrictScalarsHom (maximalRealSubfield K) (liftOfIsConj hc σ) = σ * c := by
  rw [liftOfIsConj, dite_eq_right_of_eq_false (eq_false hσ)]
  -- `ofCommutes` keeps the underlying ring automorphism
  rfl

/-- The lift is a left inverse of restriction of scalars. -/
@[simp]
theorem liftOfIsConj_restrictScalarsHom (τ : Gal(Ω/K)) :
    liftOfIsConj hc (τ.restrictScalars (maximalRealSubfield K)) = τ :=
  AlgEquiv.restrictScalarsHom_injective (maximalRealSubfield K) <| by
    rw [restrictScalarsHom_liftOfIsConj_of_forall hc fun x ↦ τ.commutes x,
      AlgEquiv.restrictScalarsHom_apply]

/-- Conjugation by a complex conjugation `c` as an automorphism of `Gal(Ω/K)`. -/
def conjOfIsConj : Gal(Ω/K) ≃* Gal(Ω/K) :=
  RingEquiv.algAutCongr (complexConj K).toRingEquiv c.toRingEquiv (apply_algebraMap_of_isConj hc)

/-- Conjugation by `c` restricts to conjugation by `c` in `Gal(Ω/K⁺)`. -/
theorem restrictScalarsHom_conjOfIsConj (τ : Gal(Ω/K)) :
    AlgEquiv.restrictScalarsHom (maximalRealSubfield K) (conjOfIsConj hc τ) =
      c * AlgEquiv.restrictScalarsHom (maximalRealSubfield K) τ * c := by
  ext x
  have hx : c.symm x = c x := c.symm_apply_eq.2 (ComplexEmbedding.isConj_apply_apply hc x).symm
  simp only [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply, conjOfIsConj,
    RingEquiv.algAutCongr_apply, AlgEquiv.mul_apply]
  simp [hx]

/-- On a `g` fixing `K`, the lift is multiplicative. -/
theorem liftOfIsConj_mul_of_forall {g : Gal(Ω/maximalRealSubfield K)}
    (hg : ∀ x : K, g (algebraMap K Ω x) = algebraMap K Ω x) (h : Gal(Ω/maximalRealSubfield K)) :
    liftOfIsConj hc (g * h) = liftOfIsConj hc g * liftOfIsConj hc h := by
  refine AlgEquiv.restrictScalarsHom_injective (maximalRealSubfield K) ?_
  rw [map_mul, restrictScalarsHom_liftOfIsConj_of_forall hc hg]
  by_cases hh : ∀ x : K, h (algebraMap K Ω x) = algebraMap K Ω x
  · rw [restrictScalarsHom_liftOfIsConj_of_forall hc hh,
      restrictScalarsHom_liftOfIsConj_of_forall hc ((forall_mul_apply_iff_of_forall hg).2 hh)]
  · rw [restrictScalarsHom_liftOfIsConj_of_not hc hh,
      restrictScalarsHom_liftOfIsConj_of_not hc (mt (forall_mul_apply_iff_of_forall hg).1 hh),
      mul_assoc]

/-- On a `g` not fixing `K`, the lift is multiplicative up to conjugating the second factor by
`c`: `lift (g h) = lift g · c (lift h) c⁻¹`. -/
theorem liftOfIsConj_mul_of_not {g : Gal(Ω/maximalRealSubfield K)}
    (hg : ¬∀ x : K, g (algebraMap K Ω x) = algebraMap K Ω x) (h : Gal(Ω/maximalRealSubfield K)) :
    liftOfIsConj hc (g * h) = liftOfIsConj hc g * conjOfIsConj hc (liftOfIsConj hc h) := by
  have hcc : c * c = 1 := AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply hc)
  refine AlgEquiv.restrictScalarsHom_injective (maximalRealSubfield K) ?_
  rw [map_mul, restrictScalarsHom_conjOfIsConj, restrictScalarsHom_liftOfIsConj_of_not hc hg]
  by_cases hh : ∀ x : K, h (algebraMap K Ω x) = algebraMap K Ω x
  · rw [restrictScalarsHom_liftOfIsConj_of_forall hc hh,
      restrictScalarsHom_liftOfIsConj_of_not hc
        (mt (forall_mul_apply_iff_of_not hg).1 (not_not.2 hh))]
    simp only [mul_assoc, ← mul_assoc c c, hcc, one_mul]
  · rw [restrictScalarsHom_liftOfIsConj_of_not hc hh,
      restrictScalarsHom_liftOfIsConj_of_forall hc ((forall_mul_apply_iff_of_not hg).2 hh)]
    simp only [mul_assoc, ← mul_assoc c c, hcc, one_mul, mul_one]

/-- The lift along a complex conjugation is continuous. -/
theorem continuous_liftOfIsConj :
    Continuous (liftOfIsConj hc) := by
  classical
  -- the automorphisms fixing `K` form the open, hence closed, image of `Gal(Ω/K)`
  have hS : IsClopen {σ : Gal(Ω/maximalRealSubfield K) |
      ∀ x : K, σ (algebraMap K Ω x) = algebraMap K Ω x} := by
    have hopen := AlgEquiv.isOpen_range_restrictScalarsHom (maximalRealSubfield K) K Ω
    rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup] at hopen
    have hset : (TauCeti.embeddingSubgroup (maximalRealSubfield K) K Ω : Set _) =
        {σ : Gal(Ω/maximalRealSubfield K) | ∀ x : K, σ (algebraMap K Ω x) = algebraMap K Ω x} :=
      Set.ext fun _ ↦ TauCeti.mem_embeddingSubgroup_iff
    exact hset ▸ ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩
  refine (AlgEquiv.isOpenEmbedding_restrictScalarsHom (maximalRealSubfield K) K Ω).isInducing
    |>.continuous_iff.2 ?_
  have hf : (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) ∘ liftOfIsConj hc) =
      fun σ : Gal(Ω/maximalRealSubfield K) ↦
        if ∀ x : K, σ (algebraMap K Ω x) = algebraMap K Ω x then σ else σ * c := by
    funext σ
    split_ifs with h
    · exact restrictScalarsHom_liftOfIsConj_of_forall hc h
    · exact restrictScalarsHom_liftOfIsConj_of_not hc h
  rw [hf]
  exact continuous_id.if (fun σ hσ ↦ by simp [hS.frontier_eq] at hσ)
    (continuous_id.mul continuous_const)

end NumberField.IsCMField
