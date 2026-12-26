/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Kummer
public import TauCeti.AlgebraicGeometry.AbelianVariety.Sha.Classical
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic

/-!
# The Selmer group of an isogeny of abelian varieties

Let `φ : A ⟶ B` be a homomorphism of abelian varieties over a field `K`, let `L` be an extension of
`K`, and let `(F i)` be a family of extensions of `L`, with embeddings `τ i : Lˢ → (F i)ˢ` of
separable closures. The Selmer group `selmerGroup φ τ` consists of the classes in
`H¹(G_L, A(Lˢ)[φ])` whose restriction to every `F i` satisfies the local Kummer condition, that is,
vanishes in `H¹(G_{F i}, A((F i)ˢ))`. Equivalently, their image in `H¹(G_L, A(Lˢ))` lies in the
Tate–Shafarevich group `A.shafarevichTateGroup τ`.

When `φ` is surjective and étale, for example an isogeny of degree invertible in `K`, the local
conditions are the images of the Kummer maps `B(F i) → H¹(G_{F i}, A((F i)ˢ)[φ])`, and there is the
**descent sequence**

```text
0 → B(L) / φ(A(L)) → Sel_φ → ker (Sha(A) → Sha(B)) → 0.
```

For `φ = [n]` the last term is `Sha(A)[n]`.

For a number field `K` and the family of its completions at all places, finite and infinite, this
is the classical Selmer group `Sel_φ(A/K)`, here `numberFieldSelmerGroup φ`, and every isogeny
satisfies the hypothesis. The Tate–Shafarevich groups in the sequence are then
`AbelianVariety.classicalSha`, defined with the local coefficients `A(K_vˢ)`.

## Main definitions

* `AbelianVariety.selmerStructure`: the Selmer structure on `A(Lˢ)[φ]` with the local Kummer
  conditions.
* `AbelianVariety.selmerGroup`: the Selmer group of `φ`.
* `AbelianVariety.kummerSelmerMap`: the map `B(L) / φ(A(L)) → Sel_φ`.
* `AbelianVariety.selmerShaMap`: the map `Sel_φ → ker (Sha(A) → Sha(B))`.
* `AbelianVariety.numberFieldSelmerGroup`: the Selmer group `Sel_φ(A/K)` over a number field.

## Main results

* `AbelianVariety.mem_selmerGroup_iff` and
  `AbelianVariety.mem_selmerGroup_iff_forall_mem_range_kummerMap`: the two descriptions of the
  Selmer group.
* `AbelianVariety.selmerGroup_eq_selmerGroup`: independence of the embeddings.
* `AbelianVariety.kerRes_mem_selmerGroup`: restriction to an extension of `L` maps the Selmer group
  into the one of the extension.
* `AbelianVariety.kummerSelmerMap_injective`, `AbelianVariety.exact_kummerSelmerMap_selmerShaMap`
  and `AbelianVariety.selmerShaMap_surjective`: exactness of the descent sequence.
* `AbelianVariety.IsIsogeny.exists_descentSequence_numberField`: the descent sequence of an
  isogeny over a number field.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology TauCeti.GlobalNumberFields

universe u

variable {K : Type u} [Field K] {A B A' B' : AbelianVariety K}

section Family

variable {L : Type u} [Field L] [Algebra K L] {I : Type*} {F : I → Type u} [∀ i, Field (F i)]
  [∀ i, Algebra K (F i)] [∀ i, Algebra L (F i)] [∀ i, IsScalarTower K L (F i)]

/-! ### The Selmer group -/

section Selmer

variable (φ : A ⟶ B) (τ : ∀ i, SeparableClosure L →ₐ[L] SeparableClosure (F i))

/-- **The Kummer Selmer structure** of a homomorphism `φ : A ⟶ B`: `A(Lˢ)[φ]` localized along the
restriction maps `kerRes (τ i) φ`, with the local Kummer condition at every `F i`. For `φ`
surjective and étale the local conditions are the images of the local Kummer maps
(`AbelianVariety.range_kummerMap`). -/
def selmerStructure :
    SelmerStructure (AbsoluteGaloisGroup L) (KerCoeff L φ) (fun i ↦ AbsoluteGaloisGroup (F i))
      (fun i ↦ KerCoeff (F i) φ) where
  groupHom i := absoluteGaloisGroupMap (τ i)
  coeffHom i := kerCoeffBaseChange φ (τ i)
  continuous_coeffHom _ := continuous_of_discreteTopology
  coeffHom_smul i := kerCoeffBaseChange_smul (τ i)
  localCondition i := localKummerCondition (F i) φ

@[simp]
theorem selmerStructure_groupHom (i : I) :
    (selmerStructure φ τ).groupHom i = absoluteGaloisGroupMap (τ i) :=
  (rfl)

@[simp]
theorem selmerStructure_coeffHom (i : I) :
    (selmerStructure φ τ).coeffHom i = kerCoeffBaseChange φ (τ i) :=
  (rfl)

@[simp]
theorem selmerStructure_localCondition (i : I) :
    (selmerStructure φ τ).localCondition i = localKummerCondition (F i) φ :=
  (rfl)

/-- The localization maps of `selmerStructure φ τ` are the restriction maps `kerRes (τ i) φ`. -/
@[simp]
theorem selmerStructure_localization (i : I) :
    (selmerStructure φ τ).localization i = kerRes (τ i) φ :=
  ((selmerStructure φ τ).localization_eq_explicitMap1 i).trans (kerRes_eq_explicitMap1 (τ i) φ).symm

/-- **The Selmer group of a homomorphism `φ : A ⟶ B`** over `L`, relative to a family of extensions
`F i` of `L`: the classes in `H¹(G_L, A(Lˢ)[φ])` whose restriction to every `F i` satisfies the
local Kummer condition. -/
def selmerGroup : AddSubgroup (H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) :=
  (selmerStructure φ τ).selmerGroup

/-- The Selmer group of `φ` is that of the Kummer Selmer structure. -/
theorem selmerGroup_def : selmerGroup φ τ = (selmerStructure φ τ).selmerGroup :=
  (rfl)

variable {φ}

/-- **A class is Selmer exactly when its image in `H¹(G_L, A(Lˢ))` lies in the Tate–Shafarevich
group.** -/
theorem mem_selmerGroup_iff {x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)} :
    x ∈ selmerGroup φ τ ↔ explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype
      continuous_of_discreteTopology x ∈ A.shafarevichTateGroup τ := by
  simp only [selmerGroup_def, SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition, mem_localKummerCondition_iff, mem_shafarevichTateGroup_iff,
    pointRes_explicitCoeff1_kerSubtype]

variable (φ) in
/-- The Selmer group is the preimage of the Tate–Shafarevich group in `H¹(G_L, A(Lˢ)[φ])`. -/
theorem selmerGroup_eq_comap :
    selmerGroup φ τ = (A.shafarevichTateGroup τ).comap
      (explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology) :=
  AddSubgroup.ext fun _ ↦ mem_selmerGroup_iff τ

/-- **The Selmer group is cut out by the images of the local Kummer maps**, for a surjective étale
homomorphism `φ`: a class is Selmer exactly when its restriction to every `F i` is the Kummer class
of a point of `B(F i)`. -/
theorem mem_selmerGroup_iff_forall_mem_range_kummerMap [Surjective (Hom.toSchemeHom φ)]
    [Etale (Hom.toSchemeHom φ)] {x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)} :
    x ∈ selmerGroup φ τ ↔ ∀ i, kerRes (τ i) φ x ∈ (kummerMap (F i) φ).range := by
  simp only [selmerGroup_def, SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition, range_kummerMap]

variable (φ) in
/-- **The Selmer group does not depend on the embeddings of separable closures.** -/
theorem selmerGroup_eq_selmerGroup
    (τ' : ∀ i, SeparableClosure L →ₐ[L] SeparableClosure (F i)) :
    selmerGroup φ τ = selmerGroup φ τ' := by
  rw [selmerGroup_eq_comap, selmerGroup_eq_comap,
    A.shafarevichTateGroup_eq_shafarevichTateGroup τ τ']

/-- **Restriction preserves Selmer groups.** Let `L'` be an extension of `L` with a family of
extensions `F' j`, each of which contains some `F i` over `L`. Then restriction to `L'` maps the
Selmer group over `L` into the one over `L'`. -/
theorem kerRes_mem_selmerGroup {L' : Type u} [Field L'] [Algebra K L'] [Algebra L L']
    [IsScalarTower K L L'] {κ : Type*} {F' : κ → Type u} [∀ j, Field (F' j)]
    [∀ j, Algebra K (F' j)] [∀ j, Algebra L (F' j)] [∀ j, Algebra L' (F' j)]
    [∀ j, IsScalarTower K L (F' j)] [∀ j, IsScalarTower K L' (F' j)]
    [∀ j, IsScalarTower L L' (F' j)] (σ : SeparableClosure L →ₐ[L] SeparableClosure L')
    (τ' : ∀ j, SeparableClosure L' →ₐ[L'] SeparableClosure (F' j))
    (h : ∀ j, ∃ i, Nonempty (F i →ₐ[L] F' j)) {x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)}
    (hx : x ∈ selmerGroup φ τ) : kerRes σ φ x ∈ selmerGroup φ τ' := by
  rw [mem_selmerGroup_iff, ← pointRes_explicitCoeff1_kerSubtype]
  exact pointRes_mem_shafarevichTateGroup τ σ τ' h ((mem_selmerGroup_iff τ).1 hx)

/-- **Commutative squares preserve Selmer groups**: for `φ ≫ β = α ≫ φ'`, the map
`H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A'(Lˢ)[φ'])` induced by `α` maps the Selmer group of `φ` into that of
`φ'`. -/
theorem explicitCoeff1_kerCoeffMap_mem_selmerGroup {φ' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B')
    (h : φ ≫ β = α ≫ φ') {x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)}
    (hx : x ∈ selmerGroup φ τ) :
    explicitCoeff1 _ _ (kerCoeffMap L α β h) continuous_of_discreteTopology x ∈
      selmerGroup φ' τ := by
  rw [mem_selmerGroup_iff] at hx ⊢
  rw [explicitCoeff1_kerSubtype_kerCoeffMap, ← coe_shafarevichTateGroupMap τ α ⟨_, hx⟩]
  exact (shafarevichTateGroupMap τ α ⟨_, hx⟩).property

end Selmer

/-! ### The descent sequence -/

section Descent

variable (φ : A ⟶ B) [Surjective (Hom.toSchemeHom φ)] [Etale (Hom.toSchemeHom φ)]
  (τ : ∀ i, SeparableClosure L →ₐ[L] SeparableClosure (F i))

/-- **Kummer classes are Selmer.** -/
theorem kummerMap_mem_selmerGroup (P : B.Points L) : kummerMap L φ P ∈ selmerGroup φ τ := by
  rw [mem_selmerGroup_iff, explicitCoeff1_kerSubtype_kummerMap]
  exact zero_mem _

/-- **The Kummer map `B(L) / φ(A(L)) → Sel_φ`**, the first map of the descent sequence. -/
def kummerSelmerMap : B.Points L ⧸ (Points.mapHom L φ).range →+ selmerGroup φ τ :=
  (kummerClassMap L φ).codRestrict _ fun x ↦ by
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact kummerClassMap_mk L φ P ▸ kummerMap_mem_selmerGroup φ τ P

/-- In `H¹(G_L, A(Lˢ)[φ])`, `kummerSelmerMap φ τ` is the Kummer map. -/
@[simp]
theorem coe_kummerSelmerMap (x : B.Points L ⧸ (Points.mapHom L φ).range) :
    (kummerSelmerMap φ τ x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) = kummerClassMap L φ x :=
  (rfl)

/-- **The map `Sel_φ → ker (Sha(A) → Sha(B))`**, the second map of the descent sequence, induced by
the inclusion of `A(Lˢ)[φ]` in `A(Lˢ)`. -/
def selmerShaMap : selmerGroup φ τ →+ (shafarevichTateGroupMap τ φ).ker :=
  (((explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology).comp
    (selmerGroup φ τ).subtype).codRestrict (A.shafarevichTateGroup τ) fun x ↦
      (mem_selmerGroup_iff τ).1 x.property).codRestrict _ fun x ↦
        AddMonoidHom.mem_ker.2 <| Subtype.ext <| (coe_shafarevichTateGroupMap τ φ _).trans <|
          (explicitCoeff1_pointCoeffMap_eq_zero_iff φ).2 ⟨x, rfl⟩

/-- In `H¹(G_L, A(Lˢ))`, `selmerShaMap φ τ` is the map induced by the inclusion of the kernel of
`φ`. -/
@[simp]
theorem coe_selmerShaMap (x : selmerGroup φ τ) :
    ((selmerShaMap φ τ x : A.shafarevichTateGroup τ) :
        H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) =
      explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology x :=
  (rfl)

/-- **The descent sequence is exact on the left**: `B(L) / φ(A(L))` injects into the Selmer
group. -/
theorem kummerSelmerMap_injective : Function.Injective (kummerSelmerMap φ τ) := fun x y h ↦
  kummerClassMap_injective L φ <| by
    rw [← coe_kummerSelmerMap φ τ x, h, coe_kummerSelmerMap]

/-- **The descent sequence is exact in the middle**: a Selmer class of `φ` vanishes in `Sha(A)`
exactly when it is a Kummer class. -/
theorem exact_kummerSelmerMap_selmerShaMap :
    Function.Exact (kummerSelmerMap φ τ) (selmerShaMap φ τ) := fun x ↦ by
  rw [← Subtype.val_inj, ← Subtype.val_inj, coe_selmerShaMap]
  refine (exact_kummerClassMap L φ x).trans ?_
  simp only [Set.mem_range, Subtype.ext_iff, coe_kummerSelmerMap]

/-- **The descent sequence is exact on the right**: every class of `Sha(A)` that `φ` sends to zero
in `Sha(B)` comes from the Selmer group. -/
theorem selmerShaMap_surjective : Function.Surjective (selmerShaMap φ τ) := fun x ↦ by
  obtain ⟨y, hy⟩ := (explicitCoeff1_pointCoeffMap_eq_zero_iff φ).1 <|
    (coe_shafarevichTateGroupMap τ φ x).symm.trans (congrArg Subtype.val x.property)
  exact ⟨⟨y, (mem_selmerGroup_iff τ).2 (hy ▸ x.val.property)⟩,
    Subtype.ext (Subtype.ext ((coe_selmerShaMap φ τ _).trans hy))⟩

end Descent

end Family

/-! ### Number fields -/

variable [NumberField K] (φ : A ⟶ B)

/-- **The Selmer group `Sel_φ(A/K)`** of a homomorphism `φ : A ⟶ B` of abelian varieties over a
number field `K`: the classes in `H¹(G_K, A(Kˢ)[φ])` that satisfy the local Kummer condition at
every place `v` of `K`, finite and infinite. The embeddings of separable closures are a fixed
choice, on which the group does not depend
(`AbelianVariety.numberFieldSelmerGroup_eq_selmerGroup`). -/
def numberFieldSelmerGroup : AddSubgroup (H1 (AbsoluteGaloisGroup K) (KerCoeff K φ)) :=
  selmerGroup φ (F := fun v : Place K ↦ v.Completion) fun _ ↦ IsSepClosed.lift

/-- Every family of embeddings of separable closures computes `Sel_φ(A/K)`. -/
theorem numberFieldSelmerGroup_eq_selmerGroup
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    numberFieldSelmerGroup φ = selmerGroup φ τ :=
  selmerGroup_eq_selmerGroup φ _ τ

variable {φ}

/-- **A class lies in `Sel_φ(A/K)` exactly when its image in `H¹(G_K, A(Kˢ))` lies in the classical
Tate–Shafarevich group.** -/
@[simp]
theorem mem_numberFieldSelmerGroup_iff {x : H1 (AbsoluteGaloisGroup K) (KerCoeff K φ)} :
    x ∈ numberFieldSelmerGroup φ ↔ explicitCoeff1 _ _ (pointCoeffMap K φ).kerSubtype
      continuous_of_discreteTopology x ∈ A.classicalSha := by
  rw [A.classicalSha_eq_shafarevichTateGroup fun _ ↦ IsSepClosed.lift]
  exact mem_selmerGroup_iff _

/-- **The Selmer group of an isogeny over a number field is cut out by the images of the local
Kummer maps** `B(K_v) → H¹(G_{K_v}, A(K_vˢ)[φ])` at all places `v`. -/
theorem IsIsogeny.mem_numberFieldSelmerGroup_iff_forall_exists (hφ : IsIsogeny φ)
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    {x : H1 (AbsoluteGaloisGroup K) (KerCoeff K φ)} :
    have := hφ.surjective
    have := hφ.etale_of_charZero
    x ∈ numberFieldSelmerGroup φ ↔
      ∀ v : Place K, ∃ P : B.Points v.Completion,
        kummerMap v.Completion φ P = kerRes (τ v) φ x := by
  have := hφ.surjective
  have := hφ.etale_of_charZero
  rw [numberFieldSelmerGroup_eq_selmerGroup φ τ, mem_selmerGroup_iff_forall_mem_range_kummerMap]
  rfl

/-- **The descent sequence of an isogeny over a number field**: for an isogeny `φ : A ⟶ B` over a
number field `K`, the Kummer map and the inclusion of the kernel of `φ` give an exact sequence
`0 → B(K) / φ(A(K)) → Sel_φ(A/K) → ker (Sha(A/K) → Sha(B/K)) → 0`, with the classical
Tate–Shafarevich groups. -/
theorem IsIsogeny.exists_descentSequence_numberField (hφ : IsIsogeny φ) :
    have := hφ.surjective
    have := hφ.etale_of_charZero
    ∃ (f : B.Points K ⧸ (Points.mapHom K φ).range →+ numberFieldSelmerGroup φ)
      (g : numberFieldSelmerGroup φ →+ (classicalShaMap φ).ker),
      (∀ P, (f (QuotientAddGroup.mk P) : H1 (AbsoluteGaloisGroup K) (KerCoeff K φ)) =
        kummerMap K φ P) ∧
      (∀ x, ((g x : A.classicalSha) : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) =
        explicitCoeff1 _ _ (pointCoeffMap K φ).kerSubtype continuous_of_discreteTopology x) ∧
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  have := hφ.surjective
  have := hφ.etale_of_charZero
  let τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion :=
    fun _ ↦ IsSepClosed.lift
  exact ⟨kummerSelmerMap φ τ, selmerShaMap φ τ,
    fun P ↦ (coe_kummerSelmerMap φ τ _).trans (kummerClassMap_mk K φ P),
    coe_selmerShaMap φ τ, kummerSelmerMap_injective φ τ, exact_kummerSelmerMap_selmerShaMap φ τ,
    selmerShaMap_surjective φ τ⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
