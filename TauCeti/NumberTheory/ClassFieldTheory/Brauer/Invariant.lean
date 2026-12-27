/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Restriction
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange

/-!
# The local invariant of the Brauer group

Let `K` be a nonarchimedean local field with separable closure `Kˢ`. This file proves that every
class of the Brauer group `Br K = H²(G_K, (Kˢ)ˣ)` is split by an unramified extension of `K`, and
constructs the **local invariant**

`inv_K : Br K ≃+ ℚ/ℤ`,

normalized by arithmetic Frobenius: on a class inflated from an unramified layer `E/K` inside
`Kˢ` it is the invariant `TauCeti.ClassFieldTheory.unramifiedInv K E` of the layer.

Let `E/K` be a finite Galois extension inside `Kˢ` of degree `n`, and let `Kₙ` be the unramified
extension of degree `n` inside `Kˢ`. The classes of `Br K` split by `E` and by `Kₙ` are the same.
Indeed, let `x ∈ H²(Gal(Kₙ/K), Kₙˣ)` and let `M = E Kₙ`. The extension `M/E` is unramified, and
the restriction of `x` to `H²(Gal(M/E), Mˣ)` has invariant `[E : K] · inv_K(x) = n · inv_K(x)`
(`TauCeti.ClassFieldTheory.unramifiedInv_map_baseChange`), which vanishes since `inv_K(x)` has
order dividing `n`. So the inflation of `x` to `Br K` is split by `E`
(`TauCeti.ClassFieldTheory.relBrInfl_mem_range_relBrInfl_iff`). The classes split by `Kₙ` thus
form a subgroup of order `n` (`TauCeti.ClassFieldTheory.natCard_H2_unramified`) of the classes
split by `E`, which have order dividing `n` (`TauCeti.natCard_H2_units_dvd_finrank`), so the two
groups agree. Since every Brauer class is split by some finite Galois extension
(`TauCeti.ClassFieldTheory.exists_relBrInfl_eq`), the unramified Brauer group
`TauCeti.ClassFieldTheory.unramifiedBr K` is all of `Br K`, and its invariant
`TauCeti.ClassFieldTheory.unramifiedBrInv K` is defined on the whole Brauer group.

Let `L/K` be a finite extension of nonarchimedean local fields, separable or not. Base change
`TauCeti.ClassFieldTheory.brBaseChange K L` multiplies the invariant by `[L : K]`. Indeed, a class
inflated from the unramified extension `K_f/K` of degree `f` has as base change the class inflated
along `H²(Gal(K_f/K), K_fˣ) → H²(Gal(L_f/L), L_fˣ)`, where `L_f/L` is the unramified extension of
degree `f`, which contains the image of `K_f` under any `K`-embedding `Kˢ → Lˢ`
(`TauCeti.unramifiedExtension_le_restrictScalars_unramifiedExtension`,
`TauCeti.ClassFieldTheory.brBaseChange_relBrInfl`), and this map multiplies the unramified
invariant by `[L : K]` (`TauCeti.ClassFieldTheory.unramifiedInv_map_baseChange`). Since
multiplication by `[L : K]` is surjective on `ℚ/ℤ`, base change is surjective.

When `L/K` is embedded in `Kˢ` by `σ`, base change is the restriction
`TauCeti.ClassFieldTheory.brRes K L σ` (`TauCeti.ClassFieldTheory.brBaseChange_eq_brRes`), so
restriction multiplies the invariant by `[L : K]` and is surjective. Corestriction
`TauCeti.ClassFieldTheory.brCor K L σ` then preserves the invariant because
`brCor ∘ brRes = [L : K]` (`TauCeti.ClassFieldTheory.brCor_brRes`).

## Main definitions

* `TauCeti.ClassFieldTheory.invMap K`: the local invariant `Br K ≃+ ℚ/ℤ`.

## Main results

* `TauCeti.ClassFieldTheory.range_relBrInfl_eq_range_relBrInfl_unramifiedExtension`: a Brauer
  class is split by a finite Galois extension of degree `n` exactly when it is split by the
  unramified extension of degree `n`.
* `TauCeti.ClassFieldTheory.unramifiedBr_eq_top`: every Brauer class is split by an unramified
  extension.
* `TauCeti.ClassFieldTheory.invMap_eq_unramifiedBrInv`: the local invariant is the invariant of
  the unramified Brauer group.
* `TauCeti.ClassFieldTheory.invMap_relBrInfl`: on a class inflated from an unramified layer, the
  invariant is the invariant `unramifiedInv` of the layer.
* `TauCeti.ClassFieldTheory.invMap_relBrInfl_unramified`: the same, for an unramified extension
  embedded in `Kˢ` by an arbitrary embedding.
* `TauCeti.ClassFieldTheory.range_invMap_comp_relBrInfl`: the invariants of the classes split by a
  finite normal extension `L/K` embedded in `Kˢ` by `σ` are the elements of `ℚ/ℤ` killed by
  `[L : K]`.
* `TauCeti.ClassFieldTheory.invMap_brBaseChange`: the base-change square
  `inv_L (brBaseChange x) = [L : K] • inv_K x`, for every finite extension `L/K` of
  nonarchimedean local fields.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_iff_finrank_nsmul_eq_zero`: a finite extension
  `L/K`, separable or not, splits exactly the Brauer classes killed by `[L : K]`.
* `TauCeti.ClassFieldTheory.brBaseChange_surjective`: base change of Brauer classes along a finite
  extension of `K` is surjective.
* `TauCeti.ClassFieldTheory.invMap_brRes`: the restriction square
  `inv_L (brRes x) = [L : K] • inv_K x`, for `L/K` embedded in `Kˢ`.
* `TauCeti.ClassFieldTheory.brRes_surjective`: restriction of Brauer classes along a finite
  extension of `K` embedded in `Kˢ` is surjective.
* `TauCeti.ClassFieldTheory.invMap_brCor`: the corestriction square `inv_K (brCor y) = inv_L y`.
* `TauCeti.ClassFieldTheory.brCor_bijective`: corestriction of Brauer classes along a finite
  extension of `K` embedded in `Kˢ` is bijective.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_of_dvd_finrank`: a finite extension of `K`,
  separable or not, of degree divisible by `n` splits every `n`-torsion Brauer class.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_of_isPrimitiveRoot`: a root of unity of
  order `q^n - 1` splits every `n`-torsion Brauer class of a nonarchimedean local field.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, Proposition 7.2 and Lemma 7.3.
* J.-P. Serre, *Local Fields*, Chapter XIII, §3.
* J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter VI (Serre, *Local
  Class Field Theory*), §1.
-/

public section
noncomputable section

open IntermediateField

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The unramified extension of degree `f` of `K` inside its separable closure. -/
local notation "𝓤" f:max => unramifiedExtension K (SeparableClosure K) f

/-- **The classes split by the unramified extension of degree `[E : K]` are split by `E`.** -/
private theorem range_relBrInfl_unramifiedExtension_le
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [Normal K E] {n : ℕ}
    (hEn : Module.finrank K E = n) :
    (relBrInfl K (𝓤 n) (𝓤 n).val).range ≤ (relBrInfl K E E.val).range := by
  have hn : n ≠ 0 := hEn ▸ Module.finrank_pos.ne'
  -- The compositum `M = E Kₙ`, as an extension of `Kₙ` and of `E`.
  let M := E ⊔ 𝓤 n
  let _ : Algebra (𝓤 n) M := (inclusion le_sup_right).toAlgebra
  let _ : Algebra E M := (inclusion le_sup_left).toAlgebra
  have : IsScalarTower K (𝓤 n) M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K E M := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional E M := FiniteDimensional.right K E M
  have : Algebra.IsSeparable K M := Algebra.IsSeparable.of_algHom K _ M.val
  have : IsGalois K M := {}
  have : IsGalois E M := IsGalois.tower_top_of_isGalois K E M
  -- `M` is generated over `E` by `Kₙ`. The images of `E` and `Kₙ` in `M` are the intermediate
  -- fields `restrict le_sup_left` and `restrict le_sup_right`, by definition of the algebra
  -- structures, and they lift to `E` and `Kₙ` in `Kˢ`.
  have hadj : adjoin E (Set.range (IsScalarTower.toAlgHom K (𝓤 n) M)) = ⊤ := by
    refine (AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top _).2
      (lift_injective M ?_)
    rw [lift_sup, lift_top]
    exact congrArg₂ (· ⊔ ·) (lift_restrict le_sup_left) (lift_restrict le_sup_right)
  -- A class inflated from `Kₙ` is split by `E` when its base change to `M/E` vanishes.
  rintro _ ⟨y, rfl⟩
  -- `M.val` restricts to the inclusions `(𝓤 n).val` and `E.val`, by definition of the algebra
  -- structures, so the splitting criterion applies to the inflations along these inclusions.
  refine (relBrInfl_mem_range_relBrInfl_iff K (𝓤 n) E M M.val y).2 ?_
  -- The canonical structures of nonarchimedean local field on `Kₙ`, `E` and `M`.
  let _ := algebraicExtensionValuativeRel K (𝓤 n)
  let _ := algebraicExtensionNormedFieldTopology K (𝓤 n)
  have := finiteExtension_isNonarchimedeanLocalField K (𝓤 n)
  have := algebraicExtension_valuativeExtension K (𝓤 n)
  have : IsUnramified K (𝓤 n) := isUnramified_unramifiedExtension
  let _ := algebraicExtensionValuativeRel K E
  let _ := algebraicExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := algebraicExtension_valuativeExtension K E
  let _ := algebraicExtensionValuativeRel K M
  let _ := algebraicExtensionNormedFieldTopology K M
  have := finiteExtension_isNonarchimedeanLocalField K M
  have : ValuativeExtension (𝓤 n) M := algebraicExtension_valuativeExtension_tower K (𝓤 n) M
  have : ValuativeExtension E M := algebraicExtension_valuativeExtension_tower K E M
  -- `M/E` is unramified, being generated over `E` by the unramified extension `Kₙ`, and
  -- `[Kₙ : K] = [E : K]`.
  have : IsUnramified E M := IsUnramified.of_adjoin_range_eq_top (K := K) (L := 𝓤 n) _ hadj
  exact map_baseChange_eq_zero_of_finrank_dvd K (𝓤 n) E M
    (by rw [finrank_unramifiedExtension hn, hEn]) y

/-- **A Brauer class is split by a finite Galois extension of degree `n` exactly when it is split
by the unramified extension of degree `n`.** For `E/K` finite normal inside `Kˢ`, the classes of
`Br K` inflated from `H²(Gal(E/K), Eˣ)` are those inflated from `H²(Gal(Kₙ/K), Kₙˣ)`, where `Kₙ` is
the unramified extension of degree `n = [E : K]` inside `Kˢ`. -/
theorem range_relBrInfl_eq_range_relBrInfl_unramifiedExtension
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [Normal K E] :
    (relBrInfl K E E.val).range =
      (relBrInfl K (𝓤 (Module.finrank K E)) (𝓤 _).val).range := by
  set n := Module.finrank K E
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  let _ := algebraicExtensionValuativeRel K (𝓤 n)
  let _ := algebraicExtensionNormedFieldTopology K (𝓤 n)
  have := finiteExtension_isNonarchimedeanLocalField K (𝓤 n)
  have := algebraicExtension_valuativeExtension K (𝓤 n)
  have : IsUnramified K (𝓤 n) := isUnramified_unramifiedExtension
  let _ := algebraicExtensionValuativeRel K E
  let _ := algebraicExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := algebraicExtension_valuativeExtension K E
  have : Algebra.IsSeparable K E := Algebra.IsSeparable.of_algHom K _ E.val
  have : IsGalois K E := {}
  -- The two groups have orders dividing `n` and equal to `n`.
  have hE : Nat.card (relBrInfl K E E.val).range ∣ n := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective (relBrInfl_injective K E E.val)).toEquiv]
    exact TauCeti.natCard_H2_units_dvd_finrank K E
  have hU : Nat.card (relBrInfl K (𝓤 n) (𝓤 n).val).range = n := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective (relBrInfl_injective K _ _)).toEquiv,
      natCard_H2_unramified, finrank_unramifiedExtension hn]
  have : Finite (relBrInfl K E E.val).range :=
    Nat.finite_of_card_ne_zero fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hE))
  exact (AddSubgroup.eq_of_le_of_card_ge (range_relBrInfl_unramifiedExtension_le K E rfl)
    (hU ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hE)).symm

/-- **Every Brauer class of a nonarchimedean local field is split by an unramified extension.** -/
@[simp]
theorem unramifiedBr_eq_top : unramifiedBr K = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨E, _, _, y, rfl⟩ := exists_relBrInfl_eq x
  obtain ⟨z, hz⟩ : relBrInfl K E E.val y ∈ (relBrInfl K (𝓤 (Module.finrank K E)) (𝓤 _).val).range :=
    range_relBrInfl_eq_range_relBrInfl_unramifiedExtension K E ▸ ⟨y, rfl⟩
  #adaptation_note /-- Between Mathlib 31ce06ea and 9a422c5b (upstream PR not yet identified),
  leaving the degree as `_` in the anonymous `ℕ+` made unification time out, so the degree is now
  given explicitly. The original proof:
  ```
  exact (mem_unramifiedBr_iff K).2 ⟨⟨_, Module.finrank_pos⟩, z, hz⟩
  ```
  -/
  exact (mem_unramifiedBr_iff K).2 ⟨⟨Module.finrank K E, Module.finrank_pos⟩, z, hz⟩

/-- **The local invariant** `inv_K : Br K ≃+ ℚ/ℤ` of a nonarchimedean local field `K`, normalized
by arithmetic Frobenius: on the classes inflated from an unramified extension `E/K` inside `Kˢ`
it is the invariant `TauCeti.ClassFieldTheory.unramifiedInv K E` of the layer
(`invMap_relBrInfl`). -/
def invMap : Br K ≃+ AddCircle (1 : ℚ) :=
  (AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr (unramifiedBr_eq_top K).symm)).trans
    (unramifiedBrInv K)

/-- The local invariant of a Brauer class is its invariant in the unramified Brauer group. -/
theorem invMap_eq_unramifiedBrInv (x : Br K) (hx : x ∈ unramifiedBr K) :
    invMap K x = unramifiedBrInv K ⟨x, hx⟩ := by
  rw [invMap, AddEquiv.trans_apply, AddEquiv.trans_apply]
  exact congrArg _ (Subtype.ext (by
    rw [AddEquiv.addSubgroupCongr_apply, AddSubgroup.topEquiv_symm_apply_coe]))

variable {K} in
/-- **The normalization of the local invariant**: a class inflated from an unramified extension
`E` of `K` inside `Kˢ` has invariant its invariant `unramifiedInv K E` in the layer
`H²(Gal(E/K), Eˣ)`. -/
@[simp]
theorem invMap_relBrInfl (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsGalois K E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [ValuativeExtension K E] [IsUnramified K E]
    (y : groupCohomology (Rep.ofMulDistribMulAction Gal(E/K) Eˣ) 2) :
    invMap K (relBrInfl K E E.val y) = unramifiedInv K E y :=
  (invMap_eq_unramifiedBrInv K _ _).trans (unramifiedBrInv_relBrInfl E y)

/-- The local invariant of a class inflated from a finite unramified Galois extension `L/K`,
embedded in `Kˢ` by an arbitrary `ι`, is its invariant `unramifiedInv K L` in the layer
`H²(Gal(L/K), Lˣ)`. -/
theorem invMap_relBrInfl_unramified (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    [IsGalois K L] [IsUnramified K L] (ι : L →ₐ[K] SeparableClosure K)
    (y : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2) :
    invMap K (relBrInfl K L ι y) = unramifiedInv K L y := by
  -- Transport `y` to the image `E = ι(L)`, an unramified layer inside `Kˢ`.
  let E := ι.fieldRange
  let e : L ≃ₐ[K] E := ι.equivFieldRange
  let _ : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  let _ := algebraicExtensionValuativeRel K E
  let _ := algebraicExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := algebraicExtension_valuativeExtension K E
  have : IsGalois K E := IsGalois.of_algEquiv e
  have : IsUnramified K E := IsUnramified.of_algEquiv e
  let _ : Algebra L E := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algHom e.toAlgHom
  have : ValuativeExtension L E := e.toAlgHom.valuativeExtension
  have hι : E.val.comp (IsScalarTower.toAlgHom K L E) = ι :=
    AlgHom.ext fun x => AlgHom.equivFieldRange_apply_coe ι x
  rw [← unramifiedInv_map K L E y, ← invMap_relBrInfl E, relBrInfl_map, hι]

/-! ### Base change, restriction and corestriction -/

section Restriction

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] (σ : L →ₐ[K] SeparableClosure K)

/-- The unramified extension of degree `f` of `L` inside its separable closure. -/
local notation "𝓥" f:max => unramifiedExtension L (SeparableClosure L) f

/-- **The base-change square of the local invariant**: base change of Brauer classes along a
finite extension `L/K` of nonarchimedean local fields, separable or not, multiplies the invariant
by the degree, `inv_L (x ⊗ L) = [L : K] · inv_K x`. -/
@[simp]
theorem invMap_brBaseChange (x : Br K) :
    invMap L (brBaseChange K L x) = Module.finrank K L • invMap K x := by
  -- `x` is inflated from the unramified extension `K_f/K` of some degree `f`. Its base change is
  -- inflated from the unramified extension `L_f/L` of degree `f`, which contains the image of
  -- `K_f` under an embedding `Kˢ → Lˢ`, and the base change from `K_f/K` to `L_f/L` multiplies
  -- the unramified invariant by `[L : K]`.
  obtain ⟨f, y, rfl⟩ := (mem_unramifiedBr_iff K).1 (unramifiedBr_eq_top K ▸ AddSubgroup.mem_top x)
  let ψ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  have hψ (e : 𝓤 f) : ψ (e : SeparableClosure K) ∈ 𝓥 f :=
    unramifiedExtension_le_restrictScalars_unramifiedExtension (K := K) L f
      (map_unramifiedExtension_le f ψ ((mem_map _).2 ⟨e, e.property, rfl⟩))
  -- The embedding `K_f → L_f` induced by `ψ`.
  let ι : 𝓤 f →ₐ[K] 𝓥 f :=
    (ψ.comp (𝓤 f).val).codRestrict ((𝓥 f).restrictScalars K).toSubalgebra hψ
  let _ : Algebra (𝓤 f) (𝓥 f) := ι.toAlgebra
  have : IsScalarTower K (𝓤 f) (𝓥 f) := .of_algebraMap_eq fun c => (ι.commutes c).symm
  -- The canonical structures of nonarchimedean local field on `K_f` and `L_f`.
  let _ := algebraicExtensionValuativeRel K (𝓤 f)
  let _ := algebraicExtensionNormedFieldTopology K (𝓤 f)
  have := finiteExtension_isNonarchimedeanLocalField K (𝓤 f)
  have := algebraicExtension_valuativeExtension K (𝓤 f)
  have : IsUnramified K (𝓤 f) := isUnramified_unramifiedExtension
  let _ := algebraicExtensionValuativeRel L (𝓥 f)
  let _ := algebraicExtensionNormedFieldTopology L (𝓥 f)
  have := finiteExtension_isNonarchimedeanLocalField L (𝓥 f)
  have := algebraicExtension_valuativeExtension L (𝓥 f)
  have : IsUnramified L (𝓥 f) := isUnramified_unramifiedExtension
  have : ValuativeExtension K (𝓥 f) := ValuativeExtension.trans K L (𝓥 f)
  have : ValuativeExtension (𝓤 f) (𝓥 f) := ι.valuativeExtension
  rw [brBaseChange_relBrInfl K L (𝓤 f) (𝓥 f) (𝓤 f).val (𝓥 f).val y, invMap_relBrInfl,
    invMap_relBrInfl, unramifiedInv_map_baseChange]

/-- **The restriction square of the local invariant**: restriction of Brauer classes along a
finite extension `L/K` of nonarchimedean local fields embedded in `Kˢ` by `σ` multiplies the
invariant by the degree, `inv_L (res x) = [L : K] · inv_K x`. -/
@[simp]
theorem invMap_brRes (x : Br K) :
    invMap L (brRes K L σ x) = Module.finrank K L • invMap K x := by
  rw [← brBaseChange_eq_brRes K L σ, invMap_brBaseChange]

end Restriction

section FiniteExtension

variable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- For a finite extension `L/K` there is an identification `Br L ≃+ ℚ/ℤ` under which base change
from `K` multiplies the invariant by `[L : K]`: the local invariant of `L`, a nonarchimedean local
field for the unique extension of the valuation of `K`. -/
private theorem exists_addEquiv_brBaseChange :
    ∃ e : Br L ≃+ AddCircle (1 : ℚ),
      ∀ x, e (brBaseChange K L x) = Module.finrank K L • invMap K x := by
  let _ := algebraicExtensionValuativeRel K L
  let _ := algebraicExtensionNormedFieldTopology K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have := algebraicExtension_valuativeExtension K L
  exact ⟨invMap L, invMap_brBaseChange K L⟩

/-- **A finite extension `L/K` splits a Brauer class of a nonarchimedean local field `K` exactly when
`[L : K]` kills the class**, since base change multiplies the invariant by `[L : K]`. The extension
need not be separable. -/
theorem brBaseChange_eq_zero_iff_finrank_nsmul_eq_zero (x : Br K) :
    brBaseChange K L x = 0 ↔ Module.finrank K L • x = 0 := by
  obtain ⟨e, he⟩ := exists_addEquiv_brBaseChange K L
  rw [← e.map_eq_zero_iff, he, ← map_nsmul, (invMap K).map_eq_zero_iff]

/-- **The degree-`n` piece of the Brauer group.** For a finite normal extension `L` of a
nonarchimedean local field `K`, embedded in `Kˢ` by `σ`, the invariants of the classes split by `L`
are exactly the elements of `ℚ/ℤ` killed by `[L : K]`. -/
theorem range_invMap_comp_relBrInfl [Normal K L] :
    Set.range (invMap K ∘ relBrInfl K L σ) =
      (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (Module.finrank K L) :
        Set (AddCircle (1 : ℚ))) := by
  ext t
  simp only [Set.mem_range, Function.comp_apply, SetLike.mem_coe,
    AddSubgroup.torsionBy.nsmul_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hx := (mem_range_relBrInfl_iff_brBaseChange_eq_zero K L σ _).mp ⟨x, rfl⟩
    rw [← map_nsmul, (brBaseChange_eq_zero_iff_finrank_nsmul_eq_zero K L _).1 hx, map_zero]
  · intro ht
    have hb : brBaseChange K L ((invMap K).symm t) = 0 := by
      rw [brBaseChange_eq_zero_iff_finrank_nsmul_eq_zero, ← map_nsmul, ht, map_zero]
    obtain ⟨y, hy⟩ := (mem_range_relBrInfl_iff_brBaseChange_eq_zero K L σ _).mpr hb
    exact ⟨y, by rw [hy, AddEquiv.apply_symm_apply]⟩

/-- **Base change of Brauer classes along a finite extension of a nonarchimedean local field**,
separable or not, **is surjective**, since multiplication by `[L : K]` is surjective on `ℚ/ℤ`. -/
theorem brBaseChange_surjective : Function.Surjective (brBaseChange K L) := by
  obtain ⟨e, he⟩ := exists_addEquiv_brBaseChange K L
  have hn : (Module.finrank K L : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  intro y
  obtain ⟨q, hq⟩ := IsDivisibleBy.surjective_smul _ ℤ hn (e y)
  refine ⟨(invMap K).symm q, e.injective ?_⟩
  rw [he, AddEquiv.apply_symm_apply, ← natCast_zsmul]
  exact hq

/-- **Restriction of Brauer classes along a finite extension of a nonarchimedean local field
embedded in `Kˢ` is surjective**, since it is base change. -/
theorem brRes_surjective : Function.Surjective (brRes K L σ) :=
  brBaseChange_eq_brRes K L σ ▸ brBaseChange_surjective K L

/-- **A finite extension of degree divisible by `n` splits every `n`-torsion Brauer class** of a
nonarchimedean local field, since the degree kills the class. The extension need not be
separable. -/
theorem brBaseChange_eq_zero_of_dvd_finrank {n : ℕ}
    (hn : n ∣ Module.finrank K L) (x : Br K) (hx : n • x = 0) : brBaseChange K L x = 0 := by
  obtain ⟨m, hm⟩ := hn
  rw [brBaseChange_eq_zero_iff_finrank_nsmul_eq_zero, hm, mul_nsmul, hx, nsmul_zero]

/-- **The corestriction square of the local invariant**: corestriction of Brauer classes along a
finite extension `L/K` of nonarchimedean local fields embedded in `Kˢ` by `σ` preserves the
invariant, `inv_K (cor y) = inv_L y`. -/
@[simp]
theorem invMap_brCor [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension K L] (y : Br L) : invMap K (brCor K L σ y) = invMap L y := by
  obtain ⟨x, rfl⟩ := brRes_surjective K L σ y
  rw [brCor_brRes, map_nsmul, invMap_brRes]

/-- **Corestriction of Brauer classes along a finite extension of a nonarchimedean local field
embedded in `Kˢ` is bijective**, since it preserves the invariant. -/
theorem brCor_bijective : Function.Bijective (brCor K L σ) := by
  let _ := algebraicExtensionValuativeRel K L
  let _ := algebraicExtensionNormedFieldTopology K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have := algebraicExtension_valuativeExtension K L
  have h : ⇑(brCor K L σ) = (invMap K).symm ∘ invMap L :=
    funext fun y => (invMap K).eq_symm_apply.2 (invMap_brCor K L σ y)
  rw [h]
  exact (invMap K).symm.bijective.comp (invMap L).bijective

end FiniteExtension

open _root_.ValuativeRel

/-- Adjoining a primitive `(q^n - 1)`-st root of unity splits every `n`-torsion Brauer class
of a nonarchimedean local field with residue cardinality `q`. The extension need not be finite
or carry a valuation. -/
theorem brBaseChange_eq_zero_of_isPrimitiveRoot
    {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field L] [Algebra F L]
    {n : ℕ} (hn : n ≠ 0) {ζ : L} (hζ : IsPrimitiveRoot ζ (Nat.card 𝓀[F] ^ n - 1))
    (x : Br F) (hx : n • x = 0) : brBaseChange F L x = 0 := by
  let E := unramifiedExtension F L n
  have hE : brBaseChange F E x = 0 :=
    brBaseChange_eq_zero_of_dvd_finrank F E
      (finrank_unramifiedExtension_of_isPrimitiveRoot hn hζ).symm.dvd x hx
  rw [← brBaseChange_brBaseChange F E L, hE, map_zero]

end TauCeti.ClassFieldTheory
