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
`A.classicalSha`; this inclusion is `AbelianVariety.shaToClassicalSha`. It is an equality
(`AbelianVariety.shaEquivClassicalSha`, in
`TauCeti/AlgebraicGeometry/AbelianVariety/Sha/Comparison.lean`), because that map is injective on
the classes that come from `H¹(K, A)` (Milne, Remark 3.10).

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
* `AbelianVariety.ker_shafarevichTateMap`, `AbelianVariety.mem_ker_shafarevichTateMap_iff` and
  `AbelianVariety.mem_ker_classicalShaMap_iff`: the kernels of the induced maps, in `H¹`.
* `AbelianVariety.shafarevichTateMap_mul` and `AbelianVariety.classicalShaMap_mul`: the induced maps
  are additive for the pointwise group law on homomorphisms.
* `AbelianVariety.shafarevichTateMap_mulBy` and `AbelianVariety.classicalShaMap_mulBy`: `[n]`
  induces multiplication by `n`.
* `AbelianVariety.ker_shafarevichTateMap_le_torsionBy` and
  `AbelianVariety.ker_classicalShaMap_le_torsionBy`: if `φ ≫ ψ = [n]`, the kernel of the map induced
  by `φ` is killed by `n`.
* `AbelianVariety.shaToClassicalSha_injective` and `AbelianVariety.shaToClassicalSha_shaMap`: the
  comparison with `A.sha` is injective and natural in `A`.

## Implementation notes

The definitions of `shafarevichTateGroup`, `classicalSha` and `classicalShaMap` are exposed. They
specialize a Selmer group and a family of extensions, and types depend on them, so results about the
general notions apply to them without transport between equal subgroups.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3, Remark 3.10, and §6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology TauCeti.GlobalNumberFields
open scoped Hom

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
@[expose] def shafarevichTateGroup : AddSubgroup (H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) :=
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

/-- The kernel of `shafarevichTateMap τ φ` is that of the map induced by `φ` from
`A.shafarevichTateGroup τ` to `H¹(G_L, B(Lˢ))`. -/
theorem ker_shafarevichTateMap (φ : A ⟶ B) :
    (shafarevichTateMap τ φ).ker =
      ((explicitCoeff1 _ _ (pointCoeffMap L φ) continuous_of_discreteTopology).comp
        (A.shafarevichTateGroup τ).subtype).ker :=
  AddMonoidHom.ker_codRestrict _ _ _

/-- **The kernel of the map of Tate–Shafarevich groups**: the classes of `A.shafarevichTateGroup τ`
that `φ` sends to zero in `H¹(G_L, B(Lˢ))`. -/
theorem mem_ker_shafarevichTateMap_iff {φ : A ⟶ B} {x : A.shafarevichTateGroup τ} :
    x ∈ (shafarevichTateMap τ φ).ker ↔
      explicitCoeff1 _ _ (pointCoeffMap L φ) continuous_of_discreteTopology
        (x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) = 0 := by
  rw [ker_shafarevichTateMap, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
    AddSubgroup.coe_subtype]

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

/-- The product of two homomorphisms in the pointwise group law induces the sum of their maps on
Tate–Shafarevich groups. -/
@[simp]
theorem shafarevichTateMap_mul (φ ψ : A ⟶ B) :
    shafarevichTateMap τ (φ * ψ) = shafarevichTateMap τ φ + shafarevichTateMap τ ψ :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    simp only [coe_shafarevichTateMap, explicitCoeff1_pointCoeffMap_mul, add_apply,
      AddSubgroup.coe_add]

/-- The trivial homomorphism induces the zero map on Tate–Shafarevich groups. -/
@[simp]
theorem shafarevichTateMap_one : shafarevichTateMap τ (1 : A ⟶ B) = 0 :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    simp only [coe_shafarevichTateMap, explicitCoeff1_pointCoeffMap_one, zero_apply,
      ZeroMemClass.coe_zero]

/-- A finite product of homomorphisms, for the pointwise group law, induces the sum of their maps on
Tate–Shafarevich groups. -/
@[simp]
theorem shafarevichTateMap_finset_prod {J : Type*} (s : Finset J) (g : J → (A ⟶ B)) :
    shafarevichTateMap τ (∏ j ∈ s, g j) = ∑ j ∈ s, shafarevichTateMap τ (g j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih => rw [Finset.prod_cons, Finset.sum_cons, shafarevichTateMap_mul, ih]

/-- An integer power of a homomorphism, for the pointwise group law, induces the corresponding
multiple of its map on Tate–Shafarevich groups. -/
@[simp]
theorem shafarevichTateMap_zpow (φ : A ⟶ B) (n : ℤ) :
    shafarevichTateMap τ (φ ^ n) = n • shafarevichTateMap τ φ :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    simp only [coe_shafarevichTateMap, explicitCoeff1_pointCoeffMap_zpow, smul_apply,
      AddSubgroup.coe_zsmul]

/-- The pointwise inverse of a homomorphism induces the negated map on Tate–Shafarevich groups. -/
@[simp]
theorem shafarevichTateMap_inv (φ : A ⟶ B) :
    shafarevichTateMap τ φ⁻¹ = -shafarevichTateMap τ φ :=
  AddMonoidHom.ext fun x ↦ by
    rw [neg_apply]
    refine eq_neg_of_add_eq_zero_left <|
      (DFunLike.congr_fun (shafarevichTateMap_mul τ φ⁻¹ φ) x).symm.trans ?_
    rw [inv_mul_cancel, shafarevichTateMap_one, zero_apply]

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

variable {τ} in
/-- If `φ ≫ ψ = [n]`, that is `ψ ∘ φ = [n]`, then `n` kills every class of the Tate–Shafarevich
group of `A` that `φ_*` sends to zero. -/
theorem zsmul_eq_zero_of_shafarevichTateMap_eq_zero {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ}
    (h : φ ≫ ψ = mulBy A n) {x : A.shafarevichTateGroup τ} (hx : shafarevichTateMap τ φ x = 0) :
    n • x = 0 := by
  rw [← shafarevichTateMap_mulBy, ← h, shafarevichTateMap_comp, AddMonoidHom.comp_apply, hx,
    map_zero]

/-- If `φ ≫ ψ = [n]`, the kernel of the map `φ_*` of Tate–Shafarevich groups lies in the
`n`-torsion. -/
theorem ker_shafarevichTateMap_le_torsionBy {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ}
    (h : φ ≫ ψ = mulBy A n) :
    (shafarevichTateMap τ φ).ker ≤ AddSubgroup.torsionBy (A.shafarevichTateGroup τ) n := fun _ hx ↦
  (Submodule.mem_torsionBy_iff _ _).2 (zsmul_eq_zero_of_shafarevichTateMap_eq_zero h hx)

variable {τ} in
/-- If `φ ≫ ψ = [n]` and `e` kills the Tate–Shafarevich group of `B`, then `n * e` kills that of
`A`. -/
theorem nsmul_shafarevichTateGroup_eq_zero_of_comp_eq_mulBy {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℕ}
    (h : φ ≫ ψ = mulBy A n) {e : ℕ} (he : ∀ y : B.shafarevichTateGroup τ, e • y = 0)
    (x : A.shafarevichTateGroup τ) : (n * e) • x = 0 := by
  have hx : shafarevichTateMap τ φ (e • x) = 0 := by rw [map_nsmul, he]
  rw [mul_nsmul', ← natCast_zsmul, zsmul_eq_zero_of_shafarevichTateMap_eq_zero h hx]

end Family

/-! ### Number fields -/

variable [NumberField K]

variable (A) in
/-- **The classical Tate–Shafarevich group** of an abelian variety over a number field `K`: the
classes in `H¹(G_K, A(Kˢ))` that vanish in `H¹(G_{K_v}, A(K_vˢ))` for every place `v` of `K`, finite
and infinite. The embeddings of separable closures are a fixed choice, on which the group does not
depend (`AbelianVariety.classicalSha_eq_shafarevichTateGroup`). -/
@[expose] def classicalSha : AddSubgroup (H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) :=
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
@[expose] def classicalShaMap (φ : A ⟶ B) : A.classicalSha →+ B.classicalSha :=
  shafarevichTateMap _ φ

/-- `classicalShaMap φ` is the restriction of the map induced by `φ` on `H¹(G_K, A(Kˢ))`. -/
@[simp]
theorem coe_classicalShaMap (φ : A ⟶ B) (x : A.classicalSha) :
    (classicalShaMap φ x : H1 (AbsoluteGaloisGroup K) (B.PointCoeff K)) =
      explicitCoeff1 _ _ (pointCoeffMap K φ) continuous_of_discreteTopology
        (x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) :=
  (rfl)

/-- **The kernel of the map of classical Tate–Shafarevich groups**: the classes of `A.classicalSha`
that `φ` sends to zero in `H¹(G_K, B(Kˢ))`. -/
theorem mem_ker_classicalShaMap_iff {φ : A ⟶ B} {x : A.classicalSha} :
    x ∈ (classicalShaMap φ).ker ↔
      explicitCoeff1 _ _ (pointCoeffMap K φ) continuous_of_discreteTopology
        (x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) = 0 :=
  mem_ker_shafarevichTateMap_iff _

@[simp]
theorem classicalShaMap_id : classicalShaMap (𝟙 A) = .id _ :=
  shafarevichTateMap_id _

/-- The map of classical Tate–Shafarevich groups is functorial in the abelian variety. -/
@[simp]
theorem classicalShaMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    classicalShaMap (φ ≫ ψ) = (classicalShaMap ψ).comp (classicalShaMap φ) :=
  shafarevichTateMap_comp _ φ ψ

/-- The product of two homomorphisms in the pointwise group law induces the sum of their maps on
classical Tate–Shafarevich groups. -/
@[simp]
theorem classicalShaMap_mul (φ ψ : A ⟶ B) :
    classicalShaMap (φ * ψ) = classicalShaMap φ + classicalShaMap ψ :=
  shafarevichTateMap_mul _ φ ψ

/-- The trivial homomorphism induces the zero map on classical Tate–Shafarevich groups. -/
@[simp]
theorem classicalShaMap_one : classicalShaMap (1 : A ⟶ B) = 0 :=
  shafarevichTateMap_one _

/-- A finite product of homomorphisms, for the pointwise group law, induces the sum of their maps on
classical Tate–Shafarevich groups. -/
@[simp]
theorem classicalShaMap_finset_prod {J : Type*} (s : Finset J) (g : J → (A ⟶ B)) :
    classicalShaMap (∏ j ∈ s, g j) = ∑ j ∈ s, classicalShaMap (g j) :=
  shafarevichTateMap_finset_prod _ s g

/-- An integer power of a homomorphism, for the pointwise group law, induces the corresponding
multiple of its map on classical Tate–Shafarevich groups. -/
@[simp]
theorem classicalShaMap_zpow (φ : A ⟶ B) (n : ℤ) :
    classicalShaMap (φ ^ n) = n • classicalShaMap φ :=
  shafarevichTateMap_zpow _ φ n

/-- The pointwise inverse of a homomorphism induces the negated map on classical
Tate–Shafarevich groups. -/
@[simp]
theorem classicalShaMap_inv (φ : A ⟶ B) : classicalShaMap φ⁻¹ = -classicalShaMap φ :=
  shafarevichTateMap_inv _ φ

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

/-- If `φ ≫ ψ = [n]`, that is `ψ ∘ φ = [n]`, then `n` kills every class of the classical
Tate–Shafarevich group of `A` that `φ_*` sends to zero. -/
theorem zsmul_eq_zero_of_classicalShaMap_eq_zero {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ}
    (h : φ ≫ ψ = mulBy A n) {x : A.classicalSha} (hx : classicalShaMap φ x = 0) : n • x = 0 :=
  zsmul_eq_zero_of_shafarevichTateMap_eq_zero h hx

/-- If `φ ≫ ψ = [n]`, the kernel of the map `φ_*` of classical Tate–Shafarevich groups lies in the
`n`-torsion. -/
theorem ker_classicalShaMap_le_torsionBy {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ}
    (h : φ ≫ ψ = mulBy A n) :
    (classicalShaMap φ).ker ≤ AddSubgroup.torsionBy A.classicalSha n :=
  ker_shafarevichTateMap_le_torsionBy _ h

/-- If `φ ≫ ψ = [n]` and `e` kills the classical Tate–Shafarevich group of `B`, then `n * e` kills
that of `A`. -/
theorem nsmul_classicalSha_eq_zero_of_comp_eq_mulBy {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℕ}
    (h : φ ≫ ψ = mulBy A n) {e : ℕ} (he : ∀ y : B.classicalSha, e • y = 0) (x : A.classicalSha) :
    (n * e) • x = 0 :=
  nsmul_shafarevichTateGroup_eq_zero_of_comp_eq_mulBy h he x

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
