/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Cohomology
public import TauCeti.AlgebraicGeometry.AbelianVariety.Sha.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic

/-!
# The classical Tate–Shafarevich group of an abelian variety

Let `A` be an abelian variety over a field `K`, let `L` be an extension of `K`, and let `(F i)` be a
family of extensions of `L`, with embeddings `τ i : Lˢ → (F i)ˢ` of separable closures. The
Tate–Shafarevich group of `A` over `L` relative to this family is

```text
A.shafarevichTateGroup τ = ker (H¹(G_L, A(Lˢ)) → ∏ᵢ H¹(G_{F i}, A((F i)ˢ))),
```

the group of classes whose restriction `AbelianVariety.pointRes (τ i)` vanishes for every `i`. It is
the Selmer group of the zero local conditions, and it does not depend on the embeddings `τ i`.

For a number field `K` and the family of its completions `K_v` at all places, finite and infinite,
this is the classical Tate–Shafarevich group `A.classicalSha`: the classes that become trivial in
`H¹(K_v, A(K_vˢ))` for every `v`. The group `A.sha` is defined with the coefficients `A(Kˢ)` at
every place. The map `H¹(K_v, A(Kˢ)) → H¹(K_v, A(K_vˢ))` shows that `A.sha` is contained in
`A.classicalSha`; this inclusion is `AbelianVariety.shaToClassicalSha`. It is an equality, because
that map is an isomorphism (Milne, Remark 3.10), but this is not proved here.

## Main definitions

* `AbelianVariety.shafarevichTateGroup`: the Tate–Shafarevich group relative to a family of
  extensions, the Selmer group of `AbelianVariety.shaSelmerStructure`.
* `AbelianVariety.shafarevichTateMap`: the map induced by a homomorphism `A ⟶ B`.
* `AbelianVariety.classicalSha`: the classical Tate–Shafarevich group over a number field.
* `AbelianVariety.classicalShaMap`: the map induced by a homomorphism `A ⟶ B`.
* `AbelianVariety.shaToClassicalSha`: the injection of `A.sha` into `A.classicalSha`.

## Main results

* `AbelianVariety.shafarevichTateGroup_eq_shafarevichTateGroup`: independence of the embeddings.
* `AbelianVariety.pointRes_mem_shafarevichTateGroup`: restriction to an extension of `L` maps the
  Tate–Shafarevich group into the one of the extension.
* `AbelianVariety.shafarevichTateMap_mulBy` and `AbelianVariety.classicalShaMap_mulBy`: `[n]`
  induces multiplication by `n`.
* `AbelianVariety.pointRes_eq_zero_of_resMap_eq_zero`: a class that is trivial in
  `H¹(M, A(Kˢ))` is trivial in `H¹(M, A(Mˢ))`.
* `AbelianVariety.shaToClassicalSha_injective` and `AbelianVariety.shaToClassicalSha_shaMap`: the
  comparison with `A.sha` is injective and natural in `A`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3, Remark 3.10, and §6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology TauCeti.GlobalNumberFields

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-! ### The Tate–Shafarevich group of a family of extensions -/

section Family

variable {L : Type u} [Field L] [Algebra K L] {I : Type*} {F : I → Type u} [∀ i, Field (F i)]
  [∀ i, Algebra K (F i)] [∀ i, Algebra L (F i)] [∀ i, IsScalarTower K L (F i)]
  (τ : ∀ i, SeparableClosure L →ₐ[L] SeparableClosure (F i))

variable (A) in
/-- **The Selmer structure of the Tate–Shafarevich group**: `A(Lˢ)` localized along the restriction
maps `A.pointRes (τ i)`, with the zero local condition at every `F i`. -/
def shaSelmerStructure :
    SelmerStructure (AbsoluteGaloisGroup L) (A.PointCoeff L) (fun i ↦ AbsoluteGaloisGroup (F i))
      (fun i ↦ A.PointCoeff (F i)) where
  groupHom i := absoluteGaloisGroupMap (τ i)
  coeffHom i := A.pointCoeffBaseChange (τ i)
  continuous_coeffHom _ := continuous_of_discreteTopology
  coeffHom_smul i := pointCoeffBaseChange_smul (τ i)
  localCondition _ := ⊥

@[simp]
theorem shaSelmerStructure_groupHom (i : I) :
    (A.shaSelmerStructure τ).groupHom i = absoluteGaloisGroupMap (τ i) :=
  (rfl)

@[simp]
theorem shaSelmerStructure_coeffHom (i : I) :
    (A.shaSelmerStructure τ).coeffHom i = A.pointCoeffBaseChange (τ i) :=
  (rfl)

@[simp]
theorem shaSelmerStructure_localCondition (i : I) :
    (A.shaSelmerStructure τ).localCondition i = ⊥ :=
  (rfl)

/-- The localization maps of `A.shaSelmerStructure τ` are the restriction maps
`A.pointRes (τ i)`. -/
@[simp]
theorem shaSelmerStructure_localization (i : I) :
    (A.shaSelmerStructure τ).localization i = A.pointRes (τ i) :=
  ((A.shaSelmerStructure τ).localization_eq_explicitMap1 i).trans
    (A.pointRes_eq_explicitMap1 (τ i)).symm

variable (A) in
/-- **The Tate–Shafarevich group of `A` over `L` relative to a family of extensions `F i` of `L`**:
the classes in `H¹(G_L, A(Lˢ))` whose restriction to every `F i` vanishes. For a number field and
the family of its completions at all places this is `AbelianVariety.classicalSha`. -/
def shafarevichTateGroup : AddSubgroup (H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) :=
  (A.shaSelmerStructure τ).selmerGroup

variable (A) in
/-- The Tate–Shafarevich group is the Selmer group of `A.shaSelmerStructure τ`. -/
theorem shafarevichTateGroup_def :
    A.shafarevichTateGroup τ = (A.shaSelmerStructure τ).selmerGroup :=
  (rfl)

/-- A class lies in the Tate–Shafarevich group exactly when it vanishes over every `F i`. -/
@[simp]
theorem mem_shafarevichTateGroup_iff {x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)} :
    x ∈ A.shafarevichTateGroup τ ↔ ∀ i, A.pointRes (τ i) x = 0 := by
  simp only [shafarevichTateGroup_def, SelmerStructure.mem_selmerGroup_iff,
    shaSelmerStructure_localization, shaSelmerStructure_localCondition, AddSubgroup.mem_bot]

variable (A) in
/-- **The Tate–Shafarevich group does not depend on the embeddings of separable closures.** -/
theorem shafarevichTateGroup_eq_shafarevichTateGroup
    (τ' : ∀ i, SeparableClosure L →ₐ[L] SeparableClosure (F i)) :
    A.shafarevichTateGroup τ = A.shafarevichTateGroup τ' := by
  ext x
  simp only [mem_shafarevichTateGroup_iff, pointRes_eq_pointRes (τ _) (τ' _)]

/-- **Restriction preserves Tate–Shafarevich groups.** Let `L'` be an extension of `L` with a family
of extensions `F' j`, each of which contains some `F i` over `L`. Then restriction to `L'` maps the
Tate–Shafarevich group over `L` into the one over `L'`. For `L' = L` this says that the
Tate–Shafarevich group grows when the family of extensions does. -/
theorem pointRes_mem_shafarevichTateGroup {L' : Type u} [Field L'] [Algebra K L'] [Algebra L L']
    [IsScalarTower K L L'] {κ : Type*} {F' : κ → Type u} [∀ j, Field (F' j)]
    [∀ j, Algebra K (F' j)] [∀ j, Algebra L (F' j)] [∀ j, Algebra L' (F' j)]
    [∀ j, IsScalarTower K L (F' j)] [∀ j, IsScalarTower K L' (F' j)]
    [∀ j, IsScalarTower L L' (F' j)] (σ : SeparableClosure L →ₐ[L] SeparableClosure L')
    (τ' : ∀ j, SeparableClosure L' →ₐ[L'] SeparableClosure (F' j))
    (h : ∀ j, ∃ i, Nonempty (F i →ₐ[L] F' j)) {x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)}
    (hx : x ∈ A.shafarevichTateGroup τ) : A.pointRes σ x ∈ A.shafarevichTateGroup τ' :=
  (mem_shafarevichTateGroup_iff τ').2 fun j ↦ by
    obtain ⟨i, ⟨f⟩⟩ := h j
    rw [pointRes_pointRes σ (τ' j) (compSeparableClosure σ (τ' j))]
    exact pointRes_eq_zero_of_algHom (τ i) f _ ((mem_shafarevichTateGroup_iff τ).1 hx i)

/-! ### Functoriality -/

/-- **The map of Tate–Shafarevich groups** of a homomorphism `φ : A ⟶ B`. -/
def shafarevichTateMap (φ : A ⟶ B) :
    A.shafarevichTateGroup τ →+ B.shafarevichTateGroup τ :=
  ((explicitCoeff1 _ _ (pointCoeffMap L φ) continuous_of_discreteTopology).comp
    (A.shafarevichTateGroup τ).subtype).codRestrict _ fun x ↦
      (mem_shafarevichTateGroup_iff τ).2 fun i ↦ by
        rw [AddMonoidHom.comp_apply, pointRes_explicitCoeff1_pointCoeffMap, AddSubgroup.coe_subtype,
          (mem_shafarevichTateGroup_iff τ).1 x.property i, map_zero]

/-- `shafarevichTateMap τ φ` is the restriction of the map induced by `φ` on
`H¹(G_L, A(Lˢ))`. -/
@[simp]
theorem coe_shafarevichTateMap (φ : A ⟶ B) (x : A.shafarevichTateGroup τ) :
    (shafarevichTateMap τ φ x : H1 (AbsoluteGaloisGroup L) (B.PointCoeff L)) =
      explicitCoeff1 _ _ (pointCoeffMap L φ) continuous_of_discreteTopology
        (x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) :=
  (rfl)

@[simp]
theorem shafarevichTateMap_id : shafarevichTateMap τ (𝟙 A) = .id _ :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_shafarevichTateMap]
    simp only [pointCoeffMap_id, explicitCoeff1_id, AddMonoidHom.id_apply]

/-- The map of Tate–Shafarevich groups is functorial in the abelian variety. -/
@[simp]
theorem shafarevichTateMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    shafarevichTateMap τ (φ ≫ ψ) =
      (shafarevichTateMap τ ψ).comp (shafarevichTateMap τ φ) :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [AddMonoidHom.comp_apply, coe_shafarevichTateMap, coe_shafarevichTateMap,
      coe_shafarevichTateMap]
    simp only [pointCoeffMap_comp]
    exact DFunLike.congr_fun (explicitCoeff1_comp _ _ _ _ continuous_of_discreteTopology
      continuous_of_discreteTopology) _

/-- **The endomorphism `[n]` acts on the Tate–Shafarevich group as multiplication by `n`.** -/
@[simp]
theorem shafarevichTateMap_mulBy (n : ℤ) (x : A.shafarevichTateGroup τ) :
    shafarevichTateMap τ (mulBy A n) x = n • x := by
  refine Subtype.ext ?_
  rw [coe_shafarevichTateMap, AddSubgroup.coe_zsmul]
  exact explicitCoeff1_pointCoeffMap_mulBy n _

/-- The kernel of `[n]` on the Tate–Shafarevich group is its `n`-torsion. -/
theorem ker_shafarevichTateMap_mulBy (n : ℤ) :
    (shafarevichTateMap τ (mulBy A n)).ker =
      AddSubgroup.torsionBy (A.shafarevichTateGroup τ) n := by
  ext x
  rw [AddMonoidHom.mem_ker, shafarevichTateMap_mulBy]
  exact (Submodule.mem_torsionBy_iff n x).symm

end Family

/-! ### Comparison with the coefficients `A(Kˢ)` -/

section Comparison

attribute [local instance] TopRep.distribMulAction

/-- **A class that is trivial in `H¹(M, A(Kˢ))` is trivial in `H¹(M, A(Mˢ))`.** Let `M` be an
extension of `K`. If the restriction to the absolute Galois group of `M` of a class of `H¹(K, A)`
vanishes with coefficients in `A(Kˢ)`, then its restriction `A.pointRes τ` with coefficients in
`A(Mˢ)` vanishes, for any embedding `τ` of separable closures. -/
theorem pointRes_eq_zero_of_resMap_eq_zero {M : Type u} [Field M] [Algebra K M]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure M)
    {x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)}
    (hx : (ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K M))
      (𝟙 (A.pointRep.res _)) 1).hom (A.pointRepH1Equiv x) = 0) : A.pointRes τ x = 0 := by
  let ρ := Field.absoluteGaloisGroup.map (algebraMap K M)
  -- `ρ` is restriction along some embedding `τ'` of separable closures; use it instead of `τ`.
  obtain ⟨τ', hτ'⟩ := exists_absoluteGaloisGroupMap_eq_map K M
  rw [pointRes_eq_pointRes τ τ']
  -- `Y` is `A(Kˢ)` as a representation of the absolute Galois group of `M`.
  let Y : TopRep ℤ (Field.absoluteGaloisGroup M) :=
    TopRep.res (ρ : Field.absoluteGaloisGroup M →* Field.absoluteGaloisGroup K) A.pointRep
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology A.pointRep.V)
  let e : A.PointCoeff K ≃+ Y.V := A.pointRepEquiv
  have hsmul (g : Field.absoluteGaloisGroup M) (P : A.PointCoeff K) :
      g • e P = e (absoluteGaloisGroupMap τ' (absoluteGaloisGroupRestrictEquiv M g) • P) := by
    rw [← hτ']
    exact (A.pointRepEquiv_smul (ρ g) P).symm
  have : ContinuousSMul (Field.absoluteGaloisGroup M) Y.V :=
    ⟨(continuous_smul (M := Field.absoluteGaloisGroup K) (X := A.pointRep.V)).comp
      (ρ.continuous.prodMap continuous_id)⟩
  rw [pointRepH1Equiv_apply] at hx
  have h0 := Y.explicitH1AddEquivContinuousCohomologyOfDiscrete.injective <|
    (A.pointRep.explicitH1AddEquivContinuousCohomologyOfDiscrete_map Y ρ (𝟙 _)
      (AddMonoidHom.id A.pointRep.V) (fun _ ↦ rfl) _).symm.trans <| hx.trans (map_zero _).symm
  -- Push the vanishing class forward along `A(Kˢ) → A(Mˢ)`.
  let q : Y.V →+ A.PointCoeff M :=
    (A.pointCoeffBaseChange τ').comp e.symm.toAddMonoidHom
  have hqe (P : A.PointCoeff K) : q (e P) = A.pointCoeffBaseChange τ' P :=
    congrArg _ (e.symm_apply_apply P)
  have hq (g : AbsoluteGaloisGroup M) (y : Y.V) :
      q ((absoluteGaloisGroupRestrictEquiv M).symm g • y) = g • q y := by
    obtain ⟨P, rfl⟩ := e.surjective y
    rw [hsmul, ContinuousMulEquiv.apply_symm_apply, hqe, hqe, pointCoeffBaseChange_smul]
  have h1 := congrArg (explicitMap1 _ Y.V _ _
    (absoluteGaloisGroupRestrictEquiv M).symm.toContinuousMonoidHom q
    continuous_of_discreteTopology hq) h0
  rw [map_zero] at h1
  refine Eq.trans ?_ h1
  rw [pointRes_eq_explicitMap1]
  refine DFunLike.congr_fun ((explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans
    ((explicitMap1_comp ..).trans (congrArg (AddMonoidHom.comp _) (explicitMap1_comp ..)))) x
  · refine ContinuousMonoidHom.ext fun g ↦ ?_
    refine (congrArg _ ((absoluteGaloisGroupRestrictEquiv M).apply_symm_apply g).symm).trans ?_
    exact (hτ' _).symm
  · exact AddMonoidHom.ext fun P ↦ (hqe P).symm

end Comparison

/-! ### Number fields -/

variable [NumberField K]

variable (A) in
/-- **The classical Tate–Shafarevich group** of an abelian variety over a number field `K`: the
classes in `H¹(G_K, A(Kˢ))` that vanish in `H¹(G_{K_v}, A(K_vˢ))` for every place `v` of `K`, finite
and infinite. The embeddings of separable closures are a fixed choice, on which the group does not
depend (`AbelianVariety.classicalSha_eq_shafarevichTateGroup`). -/
def classicalSha : AddSubgroup (H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) :=
  A.shafarevichTateGroup (F := fun v : Place K ↦ v.Completion) fun _ ↦ IsSepClosed.lift

variable (A) in
/-- Every family of embeddings of separable closures computes the classical Tate–Shafarevich
group. -/
theorem classicalSha_eq_shafarevichTateGroup
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    A.classicalSha = A.shafarevichTateGroup τ :=
  A.shafarevichTateGroup_eq_shafarevichTateGroup _ τ

/-- **A class lies in `A.classicalSha` exactly when it vanishes over `K_v` for every place `v`**,
for any embeddings of separable closures. -/
theorem mem_classicalSha_iff
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    {x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)} :
    x ∈ A.classicalSha ↔ ∀ v, A.pointRes (τ v) x = 0 := by
  rw [A.classicalSha_eq_shafarevichTateGroup τ, mem_shafarevichTateGroup_iff]

/-- **`Sha(A/K)` is contained in the classical Tate–Shafarevich group**: a class of `H¹(K, A)` that
vanishes in `H¹(K_v, A(Kˢ))` for every place `v` vanishes in `H¹(K_v, A(K_vˢ))` for every `v`. -/
theorem mem_classicalSha_of_pointRepH1Equiv_mem_sha
    {x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)} (hx : A.pointRepH1Equiv x ∈ A.sha) :
    x ∈ A.classicalSha :=
  (mem_classicalSha_iff fun _ ↦ IsSepClosed.lift).2 fun v ↦
    pointRes_eq_zero_of_resMap_eq_zero _ (mem_sha_iff.1 hx v)

variable (A) in
/-- **The inclusion of `Sha(A/K)`**, defined with the coefficients `A(Kˢ)` at every place, **into
the classical Tate–Shafarevich group**, defined with the coefficients `A(K_vˢ)`. -/
def shaToClassicalSha : A.sha →+ A.classicalSha :=
  (A.pointRepH1Equiv.symm.toAddMonoidHom.comp A.sha.subtype).codRestrict _ fun x ↦
    mem_classicalSha_of_pointRepH1Equiv_mem_sha <|
      (A.pointRepH1Equiv.apply_symm_apply (x : continuousCohomology 1 A.pointRep)).symm ▸ x.property

/-- `A.shaToClassicalSha` is the comparison `AbelianVariety.pointRepH1Equiv` of the two descriptions
of `H¹(K, A)`. -/
@[simp]
theorem coe_shaToClassicalSha (x : A.sha) :
    (A.shaToClassicalSha x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) =
      A.pointRepH1Equiv.symm (x : continuousCohomology 1 A.pointRep) :=
  (rfl)

variable (A) in
/-- **`Sha(A/K)` injects into the classical Tate–Shafarevich group.** -/
theorem shaToClassicalSha_injective : Function.Injective A.shaToClassicalSha := fun _ _ h ↦
  Subtype.ext (A.pointRepH1Equiv.symm.injective (congrArg Subtype.val h))

/-- **The map of classical Tate–Shafarevich groups** of a homomorphism `φ : A ⟶ B`. -/
def classicalShaMap (φ : A ⟶ B) : A.classicalSha →+ B.classicalSha :=
  shafarevichTateMap _ φ

/-- `classicalShaMap φ` is the restriction of the map induced by `φ` on `H¹(G_K, A(Kˢ))`. -/
@[simp]
theorem coe_classicalShaMap (φ : A ⟶ B) (x : A.classicalSha) :
    (classicalShaMap φ x : H1 (AbsoluteGaloisGroup K) (B.PointCoeff K)) =
      explicitCoeff1 _ _ (pointCoeffMap K φ) continuous_of_discreteTopology
        (x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) :=
  (rfl)

@[simp]
theorem classicalShaMap_id : classicalShaMap (𝟙 A) = .id _ :=
  shafarevichTateMap_id _

/-- The map of classical Tate–Shafarevich groups is functorial in the abelian variety. -/
@[simp]
theorem classicalShaMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    classicalShaMap (φ ≫ ψ) = (classicalShaMap ψ).comp (classicalShaMap φ) :=
  shafarevichTateMap_comp _ φ ψ

/-- **The endomorphism `[n]` acts on the classical Tate–Shafarevich group as multiplication by
`n`.** -/
@[simp]
theorem classicalShaMap_mulBy (n : ℤ) (x : A.classicalSha) :
    classicalShaMap (mulBy A n) x = n • x :=
  shafarevichTateMap_mulBy _ n x

/-- The kernel of `[n]` on the classical Tate–Shafarevich group is its `n`-torsion. -/
theorem ker_classicalShaMap_mulBy (n : ℤ) :
    (classicalShaMap (mulBy A n)).ker = AddSubgroup.torsionBy A.classicalSha n :=
  ker_shafarevichTateMap_mulBy _ n

/-- **The comparison of the two Tate–Shafarevich groups is natural in the abelian variety.** -/
theorem shaToClassicalSha_shaMap (φ : A ⟶ B) (x : A.sha) :
    B.shaToClassicalSha (shaMap φ x) = classicalShaMap φ (A.shaToClassicalSha x) :=
  Subtype.ext <| by
    rw [coe_shaToClassicalSha, coe_shaMap, coe_classicalShaMap, coe_shaToClassicalSha,
      AddEquiv.symm_apply_eq, pointRepH1Equiv_explicitCoeff1, AddEquiv.apply_symm_apply]

/-- The trivial abelian variety has trivial classical Tate–Shafarevich group. -/
instance uniqueClassicalShaTrivial : Unique (trivial K).classicalSha where
  default := 0
  uniq x := by
    have : Subsingleton (H1 (AbsoluteGaloisGroup K) ((trivial K).PointCoeff K)) :=
      QuotientAddGroup.mk_surjective.subsingleton
    exact Subsingleton.elim _ _

end TauCeti.AlgebraicGeometry.AbelianVariety
