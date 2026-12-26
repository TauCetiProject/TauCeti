/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Kummer
public import TauCeti.AlgebraicGeometry.AbelianVariety.Sha.Classical
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Descent

/-!
# The Selmer group of an isogeny of abelian varieties

Let `φ : A ⟶ B` be a homomorphism of abelian varieties over a field `K`, let `L` be an extension of
`K`, and let `(F i)` be a family of extensions of `L`, with embeddings `τ i : Lˢ → (F i)ˢ` of
separable closures. The Selmer group `selmerGroup φ τ` consists of the classes in
`H¹(G_L, A(Lˢ)[φ])` whose restriction to every `F i` satisfies the local Kummer condition, that is,
vanishes in `H¹(G_{F i}, A((F i)ˢ))`. Equivalently, their image in `H¹(G_L, A(Lˢ))` lies in the
Tate–Shafarevich group `A.shafarevichTateGroup τ`.

When `φ` is étale, for example an isogeny of degree invertible in `K`, the local conditions are the
images of the Kummer maps `B(F i) → H¹(G_{F i}, A((F i)ˢ)[φ])`, and there is the **descent
sequence**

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
* `AbelianVariety.selmerMap` and `AbelianVariety.numberFieldSelmerMap`: the maps of Selmer groups
  induced by a commutative square `φ ≫ β = α ≫ φ'`.
* `AbelianVariety.kummerSelmerMap`: the map `B(L) / φ(A(L)) → Sel_φ`.
* `AbelianVariety.selmerShaMap`: the map `Sel_φ → ker (Sha(A) → Sha(B))`.
* `AbelianVariety.numberFieldSelmerGroup`: the Selmer group `Sel_φ(A/K)` over a number field.
* `AbelianVariety.numberFieldKummerSelmerMap` and `AbelianVariety.numberFieldSelmerShaMap`: the two
  maps of the descent sequence over a number field.

## Main results

* `AbelianVariety.mem_selmerGroup_iff` and
  `AbelianVariety.mem_selmerGroup_iff_forall_mem_range_kummerMap`: the two descriptions of the
  Selmer group.
* `AbelianVariety.selmerGroup_eq_selmerGroup`: independence of the embeddings.
* `AbelianVariety.kerRes_mem_selmerGroup`: restriction to an extension of `L` maps the Selmer group
  into the one of the extension.
* `AbelianVariety.kummerSelmerMap_injective`, `AbelianVariety.exact_kummerSelmerMap_selmerShaMap`
  and `AbelianVariety.selmerShaMap_surjective`: exactness of the descent sequence.
* `AbelianVariety.numberFieldKummerSelmerMap_injective`,
  `AbelianVariety.exact_numberFieldKummerSelmerMap_numberFieldSelmerShaMap` and
  `AbelianVariety.numberFieldSelmerShaMap_surjective`: exactness of the descent sequence over a
  number field.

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

variable {K : Type u} [Field K] {A B A' B' A'' B'' : AbelianVariety K}

section Family

variable {L : Type u} [Field L] [Algebra K L] {I : Type*} {F : I → Type u} [∀ i, Field (F i)]
  [∀ i, Algebra K (F i)] [∀ i, Algebra L (F i)] [∀ i, IsScalarTower K L (F i)]

/-! ### The Selmer group -/

section Selmer

variable (φ : A ⟶ B) (τ : ∀ i, SeparableClosure L →ₐ[L] SeparableClosure (F i))

/-- **The Kummer Selmer structure** of a homomorphism `φ : A ⟶ B`: `A(Lˢ)[φ]` localized along the
restriction maps `kerRes (τ i) φ`, with the local Kummer condition at every `F i`. For `φ`
étale the local conditions are the images of the local Kummer maps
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
@[simp]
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

/-- **The Selmer group is cut out by the images of the local Kummer maps**, for an étale
homomorphism `φ`: a class is Selmer exactly when its restriction to every `F i` is the Kummer class
of a point of `B(F i)`. -/
theorem mem_selmerGroup_iff_forall_mem_range_kummerMap [Etale (Hom.toSchemeHom φ)]
    {x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)} :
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
  rw [explicitCoeff1_kerSubtype_kerCoeffMap, ← coe_shafarevichTateMap τ α ⟨_, hx⟩]
  exact (shafarevichTateMap τ α ⟨_, hx⟩).property

/-- **The map of Selmer groups** of a commutative square `φ ≫ β = α ≫ φ'`, induced by `α`. -/
def selmerMap {φ' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ') :
    selmerGroup φ τ →+ selmerGroup φ' τ :=
  ((explicitCoeff1 _ _ (kerCoeffMap L α β h) continuous_of_discreteTopology).comp
    (selmerGroup φ τ).subtype).codRestrict _ fun x ↦
      explicitCoeff1_kerCoeffMap_mem_selmerGroup τ α β h x.property

/-- `selmerMap τ α β h` is the restriction of the map induced by `α` on `H¹(G_L, A(Lˢ)[φ])`. -/
@[simp]
theorem coe_selmerMap {φ' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ')
    (x : selmerGroup φ τ) :
    (selmerMap τ α β h x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ')) =
      explicitCoeff1 _ _ (kerCoeffMap L α β h) continuous_of_discreteTopology
        (x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) :=
  (rfl)

@[simp]
theorem selmerMap_id :
    selmerMap τ (𝟙 A) (𝟙 B) ((Category.comp_id φ).trans (Category.id_comp φ).symm) = .id _ :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_selmerMap]
    simp only [kerCoeffMap_id, explicitCoeff1_id, AddMonoidHom.id_apply]

/-- The maps of Selmer groups compose along composable commutative squares. -/
theorem selmerMap_selmerMap {φ' : A' ⟶ B'} {φ'' : A'' ⟶ B''} (α : A ⟶ A') (β : B ⟶ B')
    (h : φ ≫ β = α ≫ φ') (α' : A' ⟶ A'') (β' : B' ⟶ B'') (h' : φ' ≫ β' = α' ≫ φ'')
    (x : selmerGroup φ τ) :
    selmerMap τ α' β' h' (selmerMap τ α β h x) =
      selmerMap τ (α ≫ α') (β ≫ β')
        (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) x :=
  Subtype.ext <| by
    rw [coe_selmerMap, coe_selmerMap, coe_selmerMap]
    exact explicitCoeff1_explicitCoeff1 _ _ _ _ _ _ _ _ (kerCoeffMap_kerCoeffMap α β h α' β' h') _

end Selmer

/-! ### The descent sequence -/

section Descent

variable (φ : A ⟶ B) [Etale (Hom.toSchemeHom φ)]
  (τ : ∀ i, SeparableClosure L →ₐ[L] SeparableClosure (F i))

/-- The Selmer group is the preimage of the Tate–Shafarevich group along the inclusion of the Kummer
sequence, in the form used by the general descent sequence. -/
private theorem selmerGroup_eq_comap_incl :
    (selmerStructure φ τ).selmerGroup = (A.shaSelmerStructure τ).selmerGroup.comap
      (explicitCoeff1 _ _ (kummerShortExact L φ).inclDistribMulActionHom
        continuous_of_discreteTopology) := by
  simpa only [kummerShortExact_inclDistribMulActionHom, selmerGroup_def, shafarevichTateGroup_def]
    using selmerGroup_eq_comap φ τ

private theorem ker_incl_le_selmerGroup :
    (explicitCoeff1 _ _ (kummerShortExact L φ).inclDistribMulActionHom
      continuous_of_discreteTopology).ker ≤ (selmerStructure φ τ).selmerGroup :=
  SelmerStructure.ker_explicitCoeff1_le_selmerGroup _ (selmerGroup_eq_comap_incl φ τ).ge

private theorem ker_explicitDelta0_comp_eq_range :
    ((kummerShortExact L φ).explicitDelta0.comp (B.basePointEquivInvariants L).toAddMonoidHom).ker =
      (Points.mapHom L φ).range := by
  rw [← kummerMap_eq_comp, ker_kummerMap]

/-- **Kummer classes are Selmer.** -/
theorem kummerMap_mem_selmerGroup (P : B.Points L) : kummerMap L φ P ∈ selmerGroup φ τ := by
  rw [kummerMap_apply, selmerGroup_def]
  exact SelmerStructure.explicitDelta0_mem_selmerGroup _ (ker_incl_le_selmerGroup φ τ) _

/-- **The Kummer map `B(L) / φ(A(L)) → Sel_φ`**, the first map of the descent sequence. -/
def kummerSelmerMap : B.Points L ⧸ (Points.mapHom L φ).range →+ selmerGroup φ τ :=
  SelmerStructure.descentConnecting _ (ker_incl_le_selmerGroup φ τ)
    (ker_explicitDelta0_comp_eq_range φ).ge

/-- In `H¹(G_L, A(Lˢ)[φ])`, `kummerSelmerMap φ τ` is the Kummer map. -/
@[simp]
theorem coe_kummerSelmerMap (x : B.Points L ⧸ (Points.mapHom L φ).range) :
    (kummerSelmerMap φ τ x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) = kummerClassMap L φ x := by
  induction x using QuotientAddGroup.induction_on with
  | _ P =>
    rw [kummerClassMap_mk, kummerMap_apply]
    exact SelmerStructure.coe_descentConnecting_mk _ _ _ P

/-- The kernel in the general descent sequence is the kernel of `Sha(A) → Sha(B)`. -/
private def shaKerEquiv :
    ((explicitCoeff1 _ _ (kummerShortExact L φ).projDistribMulActionHom
      continuous_of_discreteTopology).comp (A.shaSelmerStructure τ).selmerGroup.subtype).ker ≃+
      (shafarevichTateMap τ φ).ker :=
  let e := AddEquiv.addSubgroupCongr (A.shafarevichTateGroup_def τ).symm
  (e.addSubgroupMap _).trans <| AddEquiv.addSubgroupCongr <| AddSubgroup.ext fun x ↦ by
    refine (AddSubgroup.mem_map_equiv (f := e)).trans ?_
    rw [mem_ker_shafarevichTateMap_iff, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, AddEquiv.addSubgroupCongr_symm_apply]
    simp only [kummerShortExact_projDistribMulActionHom]

/-- **The map `Sel_φ → ker (Sha(A) → Sha(B))`**, the second map of the descent sequence, induced by
the inclusion of `A(Lˢ)[φ]` in `A(Lˢ)`. -/
def selmerShaMap : selmerGroup φ τ →+ (shafarevichTateMap τ φ).ker :=
  (shaKerEquiv φ τ).toAddMonoidHom.comp
    (SelmerStructure.descentMap _ (selmerGroup_eq_comap_incl φ τ).le)

/-- In `H¹(G_L, A(Lˢ))`, `selmerShaMap φ τ` is the map induced by the inclusion of the kernel of
`φ`. -/
@[simp]
theorem coe_selmerShaMap (x : selmerGroup φ τ) :
    ((selmerShaMap φ τ x : A.shafarevichTateGroup τ) :
        H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) =
      explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology x := by
  simp only [← kummerShortExact_inclDistribMulActionHom]
  exact SelmerStructure.coe_descentMap _ (selmerGroup_eq_comap_incl φ τ).le x

/-- **The descent sequence is exact on the left**: `B(L) / φ(A(L))` injects into the Selmer
group. -/
theorem kummerSelmerMap_injective : Function.Injective (kummerSelmerMap φ τ) :=
  SelmerStructure.descentConnecting_injective _ _ (ker_explicitDelta0_comp_eq_range φ)

/-- **The descent sequence is exact in the middle**: a Selmer class of `φ` vanishes in `Sha(A)`
exactly when it is a Kummer class. -/
theorem exact_kummerSelmerMap_selmerShaMap :
    Function.Exact (kummerSelmerMap φ τ) (selmerShaMap φ τ) :=
  (SelmerStructure.exact_descentConnecting_descentMap _ _ _
    (B.basePointEquivInvariants L).surjective _).comp_injective _ (shaKerEquiv φ τ).injective
      (shaKerEquiv φ τ).map_zero

/-- **The descent sequence is exact on the right**: every class of `Sha(A)` that `φ` sends to zero
in `Sha(B)` comes from the Selmer group. -/
theorem selmerShaMap_surjective : Function.Surjective (selmerShaMap φ τ) :=
  (shaKerEquiv φ τ).surjective.comp
    (SelmerStructure.descentMap_surjective _ _ (selmerGroup_eq_comap_incl φ τ).ge)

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

/-- **The Selmer group over a number field is cut out by the images of the local Kummer maps**
`B(K_v) → H¹(G_{K_v}, A(K_vˢ)[φ])` at all places `v`, for an étale homomorphism `φ`. By
`AbelianVariety.IsIsogeny.etale_of_charZero` this applies to every isogeny. -/
theorem mem_numberFieldSelmerGroup_iff_forall_mem_range_kummerMap [Etale (Hom.toSchemeHom φ)]
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    {x : H1 (AbsoluteGaloisGroup K) (KerCoeff K φ)} :
    x ∈ numberFieldSelmerGroup φ ↔
      ∀ v : Place K, kerRes (τ v) φ x ∈ (kummerMap v.Completion φ).range := by
  rw [numberFieldSelmerGroup_eq_selmerGroup φ τ, mem_selmerGroup_iff_forall_mem_range_kummerMap]

/-- **Commutative squares preserve Selmer groups over a number field**: for `φ ≫ β = α ≫ φ'`, the
map `H¹(G_K, A(Kˢ)[φ]) → H¹(G_K, A'(Kˢ)[φ'])` induced by `α` maps `Sel_φ(A/K)` into
`Sel_φ'(A'/K)`. -/
theorem explicitCoeff1_kerCoeffMap_mem_numberFieldSelmerGroup {φ' : A' ⟶ B'} (α : A ⟶ A')
    (β : B ⟶ B') (h : φ ≫ β = α ≫ φ') {x : H1 (AbsoluteGaloisGroup K) (KerCoeff K φ)}
    (hx : x ∈ numberFieldSelmerGroup φ) :
    explicitCoeff1 _ _ (kerCoeffMap K α β h) continuous_of_discreteTopology x ∈
      numberFieldSelmerGroup φ' :=
  explicitCoeff1_kerCoeffMap_mem_selmerGroup _ α β h hx

/-- **The map `Sel_φ(A/K) → Sel_φ'(A'/K)`** of a commutative square `φ ≫ β = α ≫ φ'`, induced by
`α`. -/
def numberFieldSelmerMap {φ' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ') :
    numberFieldSelmerGroup φ →+ numberFieldSelmerGroup φ' :=
  selmerMap _ α β h

/-- `numberFieldSelmerMap α β h` is the restriction of the map induced by `α` on
`H¹(G_K, A(Kˢ)[φ])`. -/
@[simp]
theorem coe_numberFieldSelmerMap {φ' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ')
    (x : numberFieldSelmerGroup φ) :
    (numberFieldSelmerMap α β h x : H1 (AbsoluteGaloisGroup K) (KerCoeff K φ')) =
      explicitCoeff1 _ _ (kerCoeffMap K α β h) continuous_of_discreteTopology
        (x : H1 (AbsoluteGaloisGroup K) (KerCoeff K φ)) :=
  coe_selmerMap _ α β h x

@[simp]
theorem numberFieldSelmerMap_id :
    numberFieldSelmerMap (𝟙 A) (𝟙 B) ((Category.comp_id φ).trans (Category.id_comp φ).symm) =
      .id (numberFieldSelmerGroup φ) :=
  selmerMap_id _

/-- The maps of Selmer groups over a number field compose along composable commutative squares. -/
theorem numberFieldSelmerMap_numberFieldSelmerMap {φ' : A' ⟶ B'} {φ'' : A'' ⟶ B''} (α : A ⟶ A')
    (β : B ⟶ B') (h : φ ≫ β = α ≫ φ') (α' : A' ⟶ A'') (β' : B' ⟶ B'') (h' : φ' ≫ β' = α' ≫ φ'')
    (x : numberFieldSelmerGroup φ) :
    numberFieldSelmerMap α' β' h' (numberFieldSelmerMap α β h x) =
      numberFieldSelmerMap (α ≫ α') (β ≫ β')
        (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) x :=
  selmerMap_selmerMap _ α β h α' β' h' x

/-! ### The descent sequence over a number field

For an étale homomorphism `φ : A ⟶ B` over a number field `K`, in particular for every isogeny
(`AbelianVariety.IsIsogeny.etale_of_charZero`), the sequence
`0 → B(K) / φ(A(K)) → Sel_φ(A/K) → ker (Sha(A/K) → Sha(B/K)) → 0` is exact, with the classical
Tate–Shafarevich groups. -/

variable (φ) [Etale (Hom.toSchemeHom φ)]

omit [Etale (Hom.toSchemeHom φ)] in
/-- The kernel of `Sha(A/K) → Sha(B/K)`, computed with a family of embeddings. -/
private def classicalShaKerEquiv
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    (shafarevichTateMap τ φ).ker ≃+ (classicalShaMap φ).ker :=
  let e := AddEquiv.addSubgroupCongr (A.classicalSha_eq_shafarevichTateGroup τ).symm
  (e.addSubgroupMap _).trans <| AddEquiv.addSubgroupCongr <| AddSubgroup.ext fun x ↦ by
    refine (AddSubgroup.mem_map_equiv (f := e)).trans ?_
    rw [mem_ker_shafarevichTateMap_iff, mem_ker_classicalShaMap_iff,
      AddEquiv.addSubgroupCongr_symm_apply]

/-- **The Kummer map `B(K) / φ(A(K)) → Sel_φ(A/K)`** over a number field `K`, the first map of the
descent sequence. -/
def numberFieldKummerSelmerMap :
    B.Points K ⧸ (Points.mapHom K φ).range →+ numberFieldSelmerGroup φ :=
  kummerSelmerMap φ _

/-- In `H¹(G_K, A(Kˢ)[φ])`, `numberFieldKummerSelmerMap φ` is the Kummer map. -/
@[simp]
theorem coe_numberFieldKummerSelmerMap (x : B.Points K ⧸ (Points.mapHom K φ).range) :
    (numberFieldKummerSelmerMap φ x : H1 (AbsoluteGaloisGroup K) (KerCoeff K φ)) =
      kummerClassMap K φ x :=
  coe_kummerSelmerMap φ _ x

/-- **The map `Sel_φ(A/K) → ker (Sha(A/K) → Sha(B/K))`** over a number field `K`, the second map of
the descent sequence, induced by the inclusion of `A(Kˢ)[φ]` in `A(Kˢ)`. -/
def numberFieldSelmerShaMap : numberFieldSelmerGroup φ →+ (classicalShaMap φ).ker :=
  (classicalShaKerEquiv φ _).toAddMonoidHom.comp (selmerShaMap φ _)

/-- In `H¹(G_K, A(Kˢ))`, `numberFieldSelmerShaMap φ` is the map induced by the inclusion of the
kernel of `φ`. -/
@[simp]
theorem coe_numberFieldSelmerShaMap (x : numberFieldSelmerGroup φ) :
    ((numberFieldSelmerShaMap φ x : A.classicalSha) :
        H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) =
      explicitCoeff1 _ _ (pointCoeffMap K φ).kerSubtype continuous_of_discreteTopology x :=
  coe_selmerShaMap φ _ x

/-- **The descent sequence over a number field is exact on the left**: `B(K) / φ(A(K))` injects into
`Sel_φ(A/K)`. -/
theorem numberFieldKummerSelmerMap_injective :
    Function.Injective (numberFieldKummerSelmerMap φ) :=
  kummerSelmerMap_injective φ _

/-- **The descent sequence over a number field is exact in the middle**: a class of `Sel_φ(A/K)`
vanishes in `Sha(A/K)` exactly when it is a Kummer class. -/
theorem exact_numberFieldKummerSelmerMap_numberFieldSelmerShaMap :
    Function.Exact (numberFieldKummerSelmerMap φ) (numberFieldSelmerShaMap φ) :=
  (exact_kummerSelmerMap_selmerShaMap φ _).comp_injective _ (classicalShaKerEquiv φ _).injective
    (classicalShaKerEquiv φ _).map_zero

/-- **The descent sequence over a number field is exact on the right**: every class of `Sha(A/K)`
that `φ` sends to zero in `Sha(B/K)` comes from `Sel_φ(A/K)`. -/
theorem numberFieldSelmerShaMap_surjective : Function.Surjective (numberFieldSelmerShaMap φ) :=
  (classicalShaKerEquiv φ _).surjective.comp (selmerShaMap_surjective φ _)

end TauCeti.AlgebraicGeometry.AbelianVariety
