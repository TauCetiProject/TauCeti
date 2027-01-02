/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Transfer

/-!
# Local reciprocity and the continuous transfer

Let `L/K` be a finite extension of nonarchimedean local fields and let `U ≤ G_K` be the image of
`G_L`, an open subgroup of finite index. The continuous transfer
`TopologicalAbelianization.transfer U : G_K^ab →ₜ* U^ab` corresponds under local reciprocity to
the inclusion `Kˣ ⊆ Lˣ`:

```text
Ver (Art_K x) = Art_L x        (x ∈ Kˣ),
```

once `U^ab` is identified with `G_L^ab` through the isomorphism `G_L ≃ₜ* U`. This is the
statement on full topological abelianizations of the transfer functoriality
`TauCeti.ClassFieldTheory.transfer_eq_artinMap_unitsMap`, which computes Mathlib's discrete
transfer of a representative of `Art_K x`. It complements norm functoriality
(`TauCeti.ClassFieldTheory.artinMap_norm`), which treats the norm `Lˣ → Kˣ`; for `L/K` normal,
`TauCeti.ClassFieldTheory.mk_eq_artinMap_smul` gives equivariance under `Gal(L/K)`, and
`TauCeti.ClassFieldTheory.artinMap_congr` gives naturality under isomorphisms of local fields.
By the identity above, the transfer carries the Artin symbols of roots of unity and of principal
units of `K` to those of the same elements of `L`, which is how the transfer is read in the
anabelian reconstruction of the cyclotomic character and of the additive group of `K`.

Two models of `U` are covered:

* `TauCeti.ClassFieldTheory.transfer_artinMap`: `L` is an abstract finite extension embedded in
  the separable closure by `ι`, and `U` is any subgroup equal to the image of
  `absoluteGaloisGroupExtend K L ι`, identified with `G_L` by `absoluteGaloisGroupExtendEquiv`;
* `TauCeti.ClassFieldTheory.transfer_fixingSubgroup_artinMap`: `L = M` is a finite separable
  intermediate field of the algebraic closure of `K`, and `U = M.fixingSubgroup`, identified with
  `G_M` by `IntermediateField.absoluteGaloisGroupEquivFixingSubgroup`.

## References

* J.-P. Serre, *Local Fields*, Chapter XI, §3 (functoriality of the reciprocity map).
* J. Neukirch, *Algebraic Number Theory*, Chapter IV, §6 (the transfer in abstract class field
  theory).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Local reciprocity and the continuous transfer.** Let `L/K` be a finite extension of
nonarchimedean local fields, embedded in `Kˢ` by `ι`, and let `U ≤ G_K` be the image of `G_L`,
identified with `G_L` by `absoluteGaloisGroupExtendEquiv K L ι hU`. The continuous transfer
`G_K^ab → U^ab` carries the Artin symbol of `x ∈ Kˣ` to the Artin symbol of `x` as an element
of `Lˣ`:

```text
Ver (Art_K x) = Art_L x.
```
-/
theorem transfer_artinMap (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (ι : L →ₐ[K] SeparableClosure K) {U : Subgroup (Field.absoluteGaloisGroup K)} [U.FiniteIndex]
    (hU : (absoluteGaloisGroupExtend K L ι).range = U)
    (hUo : IsOpen (U : Set (Field.absoluteGaloisGroup K))) (x : Kˣ) :
    TopologicalAbelianization.transfer U hUo (artinMap K x) =
      (absoluteGaloisGroupExtendEquiv K L ι hU).topologicalAbelianizationCongr
        (artinMap L (Units.map (algebraMap K L : K →* L) x)) := by
  subst hU
  -- The projection of the image of `G_L` onto its abelianization factors through `G_L`.
  have h : ((absoluteGaloisGroupExtendEquiv K L ι rfl).topologicalAbelianizationCongr :
        TopologicalAbelianization (Field.absoluteGaloisGroup L) →* _).comp
      ((QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup L)).topologicalClosure).comp
        (MonoidHom.ofInjective (injective_absoluteGaloisGroupExtend K L ι)).symm.toMonoidHom) =
      QuotientGroup.mk'
        (commutator (absoluteGaloisGroupExtend K L ι).range).topologicalClosure := by
    ext g
    obtain ⟨τ, rfl⟩ :=
      (MonoidHom.ofInjective (injective_absoluteGaloisGroupExtend K L ι)).surjective g
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      QuotientGroup.mk'_apply, MonoidHom.coe_ofClass,
      ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
    exact congrArg _ (Subtype.ext ((coe_absoluteGaloisGroupExtendEquiv_apply K L ι rfl τ).trans
      (MonoidHom.ofInjective_apply _).symm))
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap K x)
  rw [← hσ, TopologicalAbelianization.transfer_mk, ← h, MonoidHom.transfer_comp]
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    transfer_eq_artinMap_unitsMap L ι x σ hσ]

/-- **Local reciprocity and the continuous transfer, for an intermediate field.** Let `M` be a
finite separable intermediate field of `AlgebraicClosure K / K` that is a nonarchimedean local
field. The continuous transfer `G_K^ab → M.fixingSubgroup^ab` carries the Artin symbol of
`x ∈ Kˣ` to the Artin symbol of `x` as an element of `Mˣ`, read in `M.fixingSubgroup^ab` through
the isomorphism `G_M ≃ₜ* M.fixingSubgroup`. -/
theorem transfer_fixingSubgroup_artinMap (M : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K M] [Algebra.IsSeparable K M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] (x : Kˣ) :
    TopologicalAbelianization.transfer M.fixingSubgroup M.fixingSubgroup_isOpen (artinMap K x) =
      M.absoluteGaloisGroupEquivFixingSubgroup.topologicalAbelianizationCongr
        (artinMap M (Units.map (algebraMap K M : K →* M) x)) := by
  let ι := IntermediateField.inclusion (le_separableClosure K (AlgebraicClosure K) M)
  have hU := range_absoluteGaloisGroupExtend_eq_fixingSubgroup M ι
    (IntermediateField.coe_inclusion (le_separableClosure K (AlgebraicClosure K) M))
  have he : absoluteGaloisGroupExtendEquiv K M ι hU = M.absoluteGaloisGroupEquivFixingSubgroup :=
    DFunLike.ext _ _ fun g ↦ Subtype.ext <|
      (coe_absoluteGaloisGroupExtendEquiv_apply K M ι hU g).trans
        (M.coe_absoluteGaloisGroupEquivFixingSubgroup_apply g).symm
  -- Instance search does not find the finite index of `M.fixingSubgroup` for the group structure
  -- of `Field.absoluteGaloisGroup K`, which agrees with that of `Gal(AlgebraicClosure K/K)` only
  -- after unfolding `Field.absoluteGaloisGroup`, so it is provided as a local instance stated for
  -- that group structure (the `show` makes the subgroup carry it).
  have : (show Subgroup (Field.absoluteGaloisGroup K) from M.fixingSubgroup).FiniteIndex :=
    inferInstanceAs M.fixingSubgroup.FiniteIndex
  exact he ▸ transfer_artinMap M ι hU M.fixingSubgroup_isOpen x

end TauCeti.ClassFieldTheory
