/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Sha
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison

/-!
# The Selmer group of an isogeny

Let `φ : W₁ → W₂` be an isogeny of elliptic curves over a field `K`, and fix a family `(L i)` of
field extensions of `K`, each with a `K`-embedding `τ i : Kˢ →ₐ[K] (L i)ˢ` of separable closures,
as for `WeierstrassCurve.selmerGroup`. Applying `τ i` to coordinates carries the kernel
`E₁(Kˢ)[φ]` into the kernel `E₁((L i)ˢ)[φ]` of the base change of `φ` to `L i`
(`TauCeti.Isogeny.kerCoeffBaseChange`), which gives restriction maps
`H¹(G_K, E₁[φ]) → H¹(G_{L i}, E₁[φ])` (`TauCeti.Isogeny.kerRes`, in
`TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/Isogeny/Restriction.lean`). Silverman's
definitions read (X.4):

```text
Sel_φ = ker (H¹(G_K, E₁[φ]) → ∏ᵢ H¹(G_{L i}, E₁((L i)ˢ))),
Sha(E₁)[φ] = ker (Sha(E₁) → H¹(G_K, E₂(Kˢ))).
```

For a number field `K` and the family of its completions at all places, these are the
`φ`-Selmer group `Sel_φ(E₁/K)` and the kernel of `φ` on the Shafarevich–Tate group of `E₁`. Here
`Sel_φ` is the Selmer group (`TauCeti.ContCohomology.SelmerStructure.selmerGroup`) of the Selmer
structure on `E₁(Kˢ)[φ]` whose local condition at `L i` is the kernel of
`H¹(G_{L i}, E₁[φ]) → H¹(G_{L i}, E₁)`. When `φ` is separable this kernel is the image of the
local Kummer map `E₂(L i) → H¹(G_{L i}, E₁[φ])`
(`TauCeti.Isogeny.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap`).

For a separable isogeny the main result is the **`φ`-descent sequence** of Selmer groups
(Silverman X.4.2)

```text
0 ⟶ E₂(K) ⧸ φ(E₁(K)) ⟶ Sel_φ ⟶ Sha(E₁)[φ] ⟶ 0,
```

obtained by restricting the global `φ`-descent sequence
`0 → E₂(K) ⧸ φ(E₁(K)) → H¹(G_K, E₁[φ]) → H¹(G_K, E₁)[φ] → 0` of
`TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/Isogeny/Descent.lean` to the Selmer
group. Applied to the dual isogeny `TauCeti.Isogeny.dual φ`, the same definitions give
`Sel_φ̂ ⊆ H¹(G_K, E₂[φ̂])`, and its descent sequence holds when `φ̂` is separable, for instance when
`deg φ` is nonzero in `K` (`TauCeti.Isogeny.isSeparable_dual_of_degree_ne_zero`).

The three Selmer groups `Sel_φ`, `Sel_m` and `Sel_φ̂`, for `m = deg φ`, are related through the
short exact sequence `0 → E₁[φ] → E₁[m] → E₂[φ̂] → 0` (`TauCeti.Isogeny.torsionShortExact`): for
a separable isogeny `φ` the sequence

```text
0 ⟶ E₂(K)[φ̂] ⧸ φ(E₁(K)[m]) ⟶ Sel_φ ⟶ Sel_m ⟶ Sel_φ̂
```

is exact (see Schaefer–Stoll). Here the first map is the Kummer map of `φ`: the kernel of
`Sel_φ → Sel_m` is the Kummer image of `E₂(K)[φ̂]`
(`TauCeti.Isogeny.selmerGroupToTorsion_eq_zero_iff`), and a point of `E₂(K)[φ̂]` has trivial
Kummer class exactly when it lies in `φ(E₁(K))` (`TauCeti.Isogeny.kummerMap_eq_zero_iff`), hence
in `φ(E₁(K)[m])`. This is the form in which the `φ`- and `φ̂`-Selmer groups bound the `m`-Selmer
group.

## Main definitions

* `TauCeti.Isogeny.selmerStructure`: the Selmer structure on `E₁(Kˢ)[φ]` whose local condition at
  `L i` is the kernel of `H¹(G_{L i}, E₁[φ]) → H¹(G_{L i}, E₁)`.
* `TauCeti.Isogeny.selmerGroup`: the `φ`-Selmer group.
* `TauCeti.Isogeny.shafarevichTateGroupKer`: the kernel `Sha(E₁)[φ]` of `φ` on the
  Shafarevich–Tate group of `E₁`.
* `TauCeti.Isogeny.kummerSelmerMap`: the Kummer map `E₂(K) ⧸ φ(E₁(K)) → Sel_φ`.
* `TauCeti.Isogeny.selmerShaMap`: the map `Sel_φ → Sha(E₁)[φ]`.
* `TauCeti.Isogeny.selmerGroupToTorsion` and `TauCeti.Isogeny.selmerGroupTorsionToDual`: the maps
  `Sel_φ → Sel_{deg φ} → Sel_φ̂`.

## Main results

* `TauCeti.Isogeny.mem_selmerGroup_iff`: a class is `φ`-Selmer exactly when its image in
  `H¹(G_K, E₁)` lies in the Shafarevich–Tate group.
* `TauCeti.Isogeny.selmerGroup_le_selmerGroup_relaxedAt`: the `φ`-Selmer group lies in any
  relaxed `φ`-Selmer group.
* `TauCeti.Isogeny.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap`: the `φ`-Selmer group
  is cut out by the images of the local Kummer maps.
* `TauCeti.Isogeny.card_shafarevichTateGroupKer_eq_card_ker_shaMap` and
  `TauCeti.Isogeny.card_sha_eq_card_shafarevichTateGroupKer_mul`: comparing
  `φ.shafarevichTateGroupKer τ` with `(ofIsogeny φ).shaMap.ker` and factoring `#Sha(W₁/K)` into
  kernel and image orders of `φ` over a number field.
* `TauCeti.Isogeny.kummerSelmerMap_injective`,
  `TauCeti.Isogeny.exact_kummerSelmerMap_selmerShaMap` and
  `TauCeti.Isogeny.selmerShaMap_surjective`: the `φ`-descent sequence
  `0 → E₂(K) ⧸ φ(E₁(K)) → Sel_φ → Sha(E₁)[φ] → 0` is exact.
* `TauCeti.Isogeny.selmerGroupToTorsion_eq_zero_iff`: the kernel of `Sel_φ → Sel_{deg φ}` is the
  Kummer image of `E₂(K)[φ̂]`.
* `TauCeti.Isogeny.exact_selmerGroupToTorsion_selmerGroupTorsionToDual`: the sequence
  `Sel_φ → Sel_{deg φ} → Sel_φ̂` is exact.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.4.
* E. F. Schaefer and M. Stoll, *How to do a `p`-descent on an elliptic curve*, Trans. Amer. Math.
  Soc. 356 (2004), 1209–1231.
-/

public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.ContCohomology

namespace TauCeti.Isogeny

open Hom (ofIsogeny)

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-! ### The Selmer group -/

variable {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (φ : Isogeny W₁.toAffine W₂.toAffine) (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))

/-- **The Selmer structure of the `φ`-Selmer group**: on `E₁(Kˢ)[φ]`, localised along the
restriction maps `τ i`, with local condition at `L i` the kernel of
`H¹(G_{L i}, E₁[φ]) → H¹(G_{L i}, E₁)`. When `φ` is separable, this kernel is the image of the
local Kummer map `E₂(L i) → H¹(G_{L i}, E₁[φ])`
(`TauCeti.Isogeny.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap`). -/
def selmerStructure :
    SelmerStructure (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff
      (fun i ↦ AbsoluteGaloisGroup (L i)) (fun i ↦ (ofIsogeny (φ.baseChange (L i))).KerCoeff) where
  groupHom i := absoluteGaloisGroupMap (τ i)
  coeffHom i := φ.kerCoeffBaseChange (τ i)
  continuous_coeffHom _ := continuous_of_discreteTopology
  coeffHom_smul i := φ.kerCoeffBaseChange_smul (τ i)
  localCondition i := (φ.baseChange (L i)).localKummerCondition

/-- The localisation maps of `selmerStructure φ τ` are the restriction maps `kerRes (τ i)`. -/
@[simp]
theorem selmerStructure_localization (i : ι) :
    (φ.selmerStructure τ).localization i = φ.kerRes (τ i) := by
  rw [SelmerStructure.localization_eq_explicitMap1, kerRes_eq_explicitMap1]
  rfl

/-- The local condition of the Selmer structure at `i` is the Kummer condition over `L i`. -/
@[simp]
theorem selmerStructure_localCondition (i : ι) :
    (φ.selmerStructure τ).localCondition i = (φ.baseChange (L i)).localKummerCondition :=
  (rfl)

/-- **The `φ`-Selmer group** of the isogeny `φ : W₁ → W₂` relative to the family of extensions
`L i` with embeddings `τ i`: the Selmer group of `selmerStructure φ τ`, that is, the classes in
`H¹(G_K, E₁(Kˢ)[φ])` whose image in `H¹(G_K, E₁(Kˢ))` lies in the Shafarevich–Tate group of `W₁`
(`TauCeti.Isogeny.mem_selmerGroup_iff`). For a number field and the family of its completions at
all places this is `Sel_φ(E₁/K)` (Silverman X.4). -/
def selmerGroup : AddSubgroup (H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :=
  (φ.selmerStructure τ).selmerGroup

/-- The isogeny Selmer group is the Selmer group of its Selmer structure. -/
theorem selmerGroup_def : φ.selmerGroup τ = (φ.selmerStructure τ).selmerGroup := by
  simp only [selmerGroup]

/-- **Silverman's description of `Sel_φ`**: a class in `H¹(G_K, E₁(Kˢ)[φ])` is `φ`-Selmer exactly
when its image in `H¹(G_K, E₁(Kˢ))` lies in the Shafarevich–Tate group of `W₁`. -/
@[simp]
theorem mem_selmerGroup_iff {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.selmerGroup τ ↔
      explicitCoeff1 _ _ (ofIsogeny φ).pointCoeffMap.kerSubtype continuous_of_discreteTopology c ∈
        W₁.shafarevichTateGroup τ := by
  simp only [selmerGroup, SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition, mem_localKummerCondition_iff,
    mem_shafarevichTateGroup_iff, pointRes_kerCoeffIncl]

/-- A class in `H¹(G_K, E₁(Kˢ)[φ])` is `φ`-Selmer exactly when its restriction to every `L i`
satisfies the local Kummer condition of the base change of `φ` to `L i`. -/
theorem mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.selmerGroup τ ↔ ∀ i, φ.kerRes (τ i) c ∈ (φ.baseChange (L i)).localKummerCondition := by
  simp only [selmerGroup, SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition]

/-- A class of `H¹(G_K, E₂[φ̂])` restricted to `L i` satisfies the local Kummer condition of the
dual of the base change of `φ` (through `TauCeti.Isogeny.dualKerRes`) exactly when it satisfies
the local condition of the `φ̂`-Selmer structure at `L i`. -/
theorem dualKerRes_mem_localKummerCondition_iff (i : ι)
    (d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    φ.dualKerRes (τ i) d ∈ (φ.baseChange (L i)).dual.localKummerCondition ↔
      φ.dual.kerRes (τ i) d ∈ (φ.dual.baseChange (L i)).localKummerCondition := by
  rw [mem_localKummerCondition_iff, mem_localKummerCondition_iff,
    explicitCoeff1_kerCoeffIncl_dualKerRes]

/-- A `φ̂`-Selmer class, restricted to `L i` into the kernel of the dual of the base change of `φ`
(`TauCeti.Isogeny.dualKerRes`), satisfies the local Kummer condition of that dual. This is the
form in which the local Tate pairings of the base changes of `φ` see the `φ̂`-Selmer group. -/
theorem dualKerRes_mem_localKummerCondition_of_mem_selmerGroup
    {d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff} (hd : d ∈ φ.dual.selmerGroup τ)
    (i : ι) : φ.dualKerRes (τ i) d ∈ (φ.baseChange (L i)).dual.localKummerCondition :=
  (φ.dualKerRes_mem_localKummerCondition_iff τ i d).mpr
    ((φ.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hd i)

/-- Imposing the local conditions along a subfamily `τ ∘ f` of the localisations gives a larger
`φ`-Selmer group. -/
theorem selmerGroup_le_comp {κ : Type*} (f : κ → ι) :
    φ.selmerGroup τ ≤ φ.selmerGroup fun j ↦ τ (f j) := fun _ hc ↦ by
  rw [mem_selmerGroup_iff] at hc ⊢
  exact W₁.shafarevichTateGroup_le_comp τ f hc

/-- Every class in `φ.selmerGroup τ` lies in the `T`-relaxed Selmer group for any set `T` of
indices. -/
theorem selmerGroup_le_selmerGroup_relaxedAt (T : Set ι) :
    φ.selmerGroup τ ≤ ((φ.selmerStructure τ).relaxedAt T).selmerGroup :=
  (φ.selmerGroup_def τ).symm ▸ (φ.selmerStructure τ).selmerGroup_le_selmerGroup_relaxedAt T

/-- **The `φ`-Selmer group is cut out by the local Kummer images**: for a separable isogeny `φ`, a
class in `H¹(G_K, E₁(Kˢ)[φ])` is `φ`-Selmer exactly when its restriction to every `L i` comes
from a point of `E₂(L i)` under the local Kummer map of `φ`. -/
theorem mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    [∀ i, DecidableEq (L i)] {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.selmerGroup τ ↔ ∀ i, φ.kerRes (τ i) c ∈ (φ.baseChange (L i)).kummerMap.range := by
  simp only [selmerGroup, SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition, ← range_kummerMap]

/-! ### The kernel of `φ` on the Shafarevich–Tate group -/

/-- **The kernel `Sha(E₁)[φ]`** of the map `Sha(E₁) → H¹(G_K, E₂)` induced by `φ`, as a subgroup
of the Shafarevich–Tate group of `W₁` relative to the family `τ`. -/
def shafarevichTateGroupKer : AddSubgroup (W₁.shafarevichTateGroup τ) :=
  ((explicitCoeff1 _ _ (ofIsogeny φ).pointCoeffMap continuous_of_discreteTopology).comp
    (W₁.shafarevichTateGroup τ).subtype).ker

@[simp]
theorem mem_shafarevichTateGroupKer_iff {c : W₁.shafarevichTateGroup τ} :
    c ∈ φ.shafarevichTateGroupKer τ ↔
      explicitCoeff1 _ _ (ofIsogeny φ).pointCoeffMap continuous_of_discreteTopology
        (c : H1 (AbsoluteGaloisGroup K) W₁.PointCoeff) = 0 :=
  (AddMonoidHom.mem_ker ..).trans (by rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype])

/-- The kernel used in the isogeny descent sequence is the kernel of the induced map on Sha. -/
theorem shafarevichTateGroupKer_eq_ker_shafarevichTateMap :
    φ.shafarevichTateGroupKer τ = ((ofIsogeny φ).shafarevichTateMap τ).ker := by
  ext c
  rw [mem_shafarevichTateGroupKer_iff, AddMonoidHom.mem_ker, ← Subtype.val_inj,
    Hom.coe_shafarevichTateMap, ZeroMemClass.coe_zero, Hom.pointH1Map_def]

section NumberField

variable [NumberField K]

/-- Over a number field `K`, the kernel `φ.shafarevichTateGroupKer τ` has the same cardinality as
`(ofIsogeny φ).shaMap.ker` for any family `τ` of embeddings over the places of `K`. -/
theorem card_shafarevichTateGroupKer_eq_card_ker_shaMap
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    Nat.card (φ.shafarevichTateGroupKer τ) = Nat.card (ofIsogeny φ).shaMap.ker := by
  rw [φ.shafarevichTateGroupKer_eq_ker_shafarevichTateMap τ, (ofIsogeny φ).card_ker_shaMap τ]

/-- **Factoring `#Sha(W₁/K)` into kernel and image orders of an isogeny**: along any family `τ`
of embeddings of separable closures over the places of a number field `K`,
`#Sha(W₁/K) = #Sha(W₁/K)[φ] · #φ(Sha(W₁/K))`. -/
theorem card_sha_eq_card_shafarevichTateGroupKer_mul
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    Nat.card W₁.sha =
      Nat.card (φ.shafarevichTateGroupKer τ) * Nat.card (ofIsogeny φ).shaMap.range := by
  rw [φ.card_shafarevichTateGroupKer_eq_card_ker_shaMap τ]
  exact (AddSubgroup.card_ker_mul_card_range (ofIsogeny φ).shaMap).symm

end NumberField

/-! ### The `φ`-descent sequence of Selmer groups -/

section Descent

variable [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]

section Kummer

variable [DecidableEq K]

/-- **Kummer classes are `φ`-Selmer**: the Kummer class of a point of `E₂(K)` lies in the
`φ`-Selmer group, since it already vanishes in `H¹(G_K, E₁(Kˢ))`. -/
theorem kummerMap_mem_selmerGroup (P : W₂.toAffine.Point) : φ.kummerMap P ∈ φ.selmerGroup τ := by
  have h : φ.kummerMap P ∈ φ.kummerMap.range := ⟨P, rfl⟩
  rw [range_kummerMap, mem_localKummerCondition_iff] at h
  rw [mem_selmerGroup_iff, h]
  exact zero_mem _

/-- **The Kummer map `E₂(K) ⧸ φ(E₁(K)) → Sel_φ`**, the first map of the `φ`-descent sequence. -/
def kummerSelmerMap :
    W₂.toAffine.Point ⧸ (ofIsogeny φ).pointMapHom.range →+ φ.selmerGroup τ :=
  φ.kummerClassMap.codRestrict _ fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | _ P => rw [kummerClassMap_mk]; exact φ.kummerMap_mem_selmerGroup τ P

@[simp]
theorem coe_kummerSelmerMap (x : W₂.toAffine.Point ⧸ (ofIsogeny φ).pointMapHom.range) :
    (φ.kummerSelmerMap τ x : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) =
      φ.kummerClassMap x :=
  (rfl)

/-- **`E₂(K) ⧸ φ(E₁(K))` injects into the `φ`-Selmer group.** -/
theorem kummerSelmerMap_injective : Function.Injective (φ.kummerSelmerMap τ) :=
  fun _ _ h ↦ φ.kummerClassMap_injective (congrArg Subtype.val h)

end Kummer

omit [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField] in
/-- **The map `Sel_φ → Sha(E₁)[φ]`**, the second map of the `φ`-descent sequence: the map induced
by the inclusion `E₁(Kˢ)[φ] → E₁(Kˢ)`, restricted to the `φ`-Selmer group. -/
def selmerShaMap : φ.selmerGroup τ →+ φ.shafarevichTateGroupKer τ where
  toFun c := ⟨⟨explicitCoeff1 _ _ (ofIsogeny φ).pointCoeffMap.kerSubtype
    continuous_of_discreteTopology c,
    (φ.mem_selmerGroup_iff τ).1 c.property⟩,
    (φ.mem_shafarevichTateGroupKer_iff τ).2 <|
      explicitCoeff1_explicitCoeff1_eq_zero _ _ (ofIsogeny φ).pointCoeffMap.kerSubtype
        (ofIsogeny φ).pointCoeffMap _ _ (fun P ↦ by
          rw [DistribMulActionHom.kerSubtype_apply]
          exact P.property)
            c⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField] in
@[simp]
theorem coe_selmerShaMap (c : φ.selmerGroup τ) :
    ((φ.selmerShaMap τ c : W₁.shafarevichTateGroup τ) :
        H1 (AbsoluteGaloisGroup K) W₁.PointCoeff) =
      explicitCoeff1 _ _ (ofIsogeny φ).pointCoeffMap.kerSubtype continuous_of_discreteTopology c :=
  (rfl)

/-- **The `φ`-descent sequence is exact at `Sel_φ`**: the kernel of `Sel_φ → Sha(E₁)[φ]` is the
image of `E₂(K) ⧸ φ(E₁(K))` under the Kummer map. -/
theorem exact_kummerSelmerMap_selmerShaMap [DecidableEq K] :
    Function.Exact (φ.kummerSelmerMap τ) (φ.selmerShaMap τ) := by
  intro c
  have hker : φ.selmerShaMap τ c = 0 ↔
      explicitCoeff1 _ _ (ofIsogeny φ).pointCoeffMap.kerSubtype
        continuous_of_discreteTopology c = 0 := by
    simp only [← Subtype.val_inj, coe_selmerShaMap, ZeroMemClass.coe_zero]
  rw [hker, ← mem_localKummerCondition_iff, ← range_kummerMap φ]
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨QuotientAddGroup.mk P, Subtype.ext ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · rw [coe_kummerSelmerMap, kummerClassMap_mk, hP]
  · induction x using QuotientAddGroup.induction_on with
    | _ P => exact ⟨P, by rw [← kummerClassMap_mk, ← φ.coe_kummerSelmerMap τ, hx]⟩

/-- **`Sel_φ → Sha(E₁)[φ]` is surjective**, the right end of the `φ`-descent sequence: a class of
`Sha(E₁)` killed by `φ` lifts to `H¹(G_K, E₁(Kˢ)[φ])` by the global `φ`-descent sequence, and every
lift is `φ`-Selmer. -/
theorem selmerShaMap_surjective : Function.Surjective (φ.selmerShaMap τ) := by
  rintro ⟨⟨c, hc⟩, hcφ⟩
  rw [mem_shafarevichTateGroupKer_iff] at hcφ
  obtain ⟨d, hd⟩ := (range_explicitCoeff1_kerCoeffIncl φ).ge (AddMonoidHom.mem_ker.2 hcφ)
  refine ⟨⟨d, (φ.mem_selmerGroup_iff τ).2 (hd ▸ hc)⟩, ?_⟩
  ext
  rw [coe_selmerShaMap]
  exact hd

end Descent

/-! ### The Selmer groups of `φ`, of `[deg φ]` and of `φ̂` -/

/-- **The map `Sel_φ → Sel_{deg φ}`** induced by the inclusion `E₁(Kˢ)[φ] → E₁(Kˢ)[deg φ]`. -/
def selmerGroupToTorsion : φ.selmerGroup τ →+ W₁.selmerGroup τ φ.degree :=
  ((explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology).comp
    (φ.selmerGroup τ).subtype).codRestrict _ fun c ↦ by
    rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, WeierstrassCurve.mem_selmerGroup_iff,
      explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff]
    exact (φ.mem_selmerGroup_iff τ).1 c.property

@[simp]
theorem coe_selmerGroupToTorsion (c : φ.selmerGroup τ) :
    (φ.selmerGroupToTorsion τ c : H1 (AbsoluteGaloisGroup K) (W₁.TorsionCoeff φ.degree)) =
      explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology c :=
  (rfl)

/-- **The map `Sel_{deg φ} → Sel_φ̂`** induced by `φ : E₁(Kˢ)[deg φ] → E₂(Kˢ)[φ̂]`: the image in
`H¹(G_K, E₂)` of the image of a `deg φ`-Selmer class is the image under `φ` of a class of
`Sha(E₁)`, hence lies in `Sha(E₂)`. -/
def selmerGroupTorsionToDual : W₁.selmerGroup τ φ.degree →+ φ.dual.selmerGroup τ :=
  ((explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology).comp
    (W₁.selmerGroup τ φ.degree).subtype).codRestrict _ fun c ↦ by
    rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, mem_selmerGroup_iff,
      explicitCoeff1_kerCoeffIncl_torsionCoeffToDualKerCoeff]
    exact (ofIsogeny φ).pointH1Map_mem_shafarevichTateGroup τ
      ((W₁.mem_selmerGroup_iff τ φ.degree).1 c.property)

@[simp]
theorem coe_selmerGroupTorsionToDual (c : W₁.selmerGroup τ φ.degree) :
    (φ.selmerGroupTorsionToDual τ c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) =
      explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology c :=
  (rfl)

section Separable

variable [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]

/-- **`Sel_φ → Sel_{deg φ} → Sel_φ̂` is exact** for a separable isogeny `φ` (see
Schaefer–Stoll): a `deg φ`-Selmer class dying in `H¹(G_K, E₂[φ̂])` comes from `H¹(G_K, E₁[φ])`,
and every such preimage is `φ`-Selmer, since it has the same image in `H¹(G_K, E₁)`. -/
theorem exact_selmerGroupToTorsion_selmerGroupTorsionToDual :
    Function.Exact (φ.selmerGroupToTorsion τ) (φ.selmerGroupTorsionToDual τ) := by
  intro c
  rw [← Subtype.val_inj, coe_selmerGroupTorsionToDual, ZeroMemClass.coe_zero,
    ← AddMonoidHom.mem_ker, ← range_explicitCoeff1_kerCoeffToTorsionCoeff]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨⟨d, (φ.mem_selmerGroup_iff τ).2 ?_⟩, Subtype.ext hd⟩, ?_⟩
  · rw [← explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff, hd]
    exact (W₁.mem_selmerGroup_iff τ φ.degree).1 c.property
  · rintro ⟨d, rfl⟩
    exact ⟨d, rfl⟩

/-- **The kernel of `Sel_φ → Sel_{deg φ}` consists of the Kummer classes of the points of `E₂(K)`
killed by `φ̂`**, for a separable isogeny `φ` (see Schaefer–Stoll). -/
theorem selmerGroupToTorsion_eq_zero_iff [DecidableEq K] {c : φ.selmerGroup τ} :
    φ.selmerGroupToTorsion τ c = 0 ↔
      ∃ Q : W₂.toAffine.Point, (ofIsogeny φ.dual).pointMap Q = 0 ∧
        φ.kummerMap Q = (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) := by
  rw [← Subtype.val_inj, coe_selmerGroupToTorsion, ZeroMemClass.coe_zero,
    explicitCoeff1_kerCoeffToTorsionCoeff_eq_zero_iff]

end Separable

end TauCeti.Isogeny
