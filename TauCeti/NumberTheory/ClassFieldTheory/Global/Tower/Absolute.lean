/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Norm
import Mathlib.FieldTheory.Normal.Closure

/-!
# Norm functoriality of the absolute global Artin map

Let `F/K` be a finite extension of number fields, with an embedding of algebraic closures
`Kᵃˡᵍ → Fᵃˡᵍ` over `K`, so that `G_F` maps to `G_K`
(`Field.absoluteGaloisGroup.mapOfAlgebra K F`). The absolute global Artin maps of `K` and `F` are
related by the idele-class norm `N_{F/K} : C_F → C_K`:

```text
Art_K (N_{F/K} c) = res (Art_F c)      in G_K^ab,
```

where `res : G_F^ab → G_K^ab` is induced by `mapOfAlgebra K F`
(`absoluteGlobalArtinMap_ideleClassNormMap`, stated for a representative `σ ∈ G_F` of
`Art_F c`). The same holds for the global Artin maps on finite ideles, with the finite adele norm
(`finiteIdeleArtinMap_unitsMap_finiteAdeleNorm`).

An element of `G_K^ab` is determined by its restrictions to the finite abelian extensions `M/K`
(`absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict`). Given `M`, put `F` and `M` into a
number field `L` that is Galois over `K` (`exists_isGalois_tower`, the normal closure of the
compositum in `Fᵃˡᵍ`). In `Gal(L/K)^ab` the finite form of the statement holds
(`globalArtinMap_ideleClassNormMap`), and restricting it to `M` gives the statement at `M`
(`globalArtinMap_ideleClassNormMap_of_le`).

## Main results

* `TauCeti.ClassFieldTheory.absoluteGlobalArtinMap_ideleClassNormMap`: the absolute Artin symbol
  of `N_{F/K}(c)` is the image in `G_K^ab` of the absolute Artin symbol of `c`.
* `TauCeti.ClassFieldTheory.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm`: the same for the global
  Artin maps on finite ideles.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, Proposition 5.2 (functoriality of the
  global reciprocity map).
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

section Restrict

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Restricting `G_F^ab` to a finite Galois layer `L/F`, reading the result in `Gal(L/K)^ab` and
restricting along `f : M →ₐ[K] L` to a finite normal `M/K` is restricting `G_F^ab` to
`Gal(M/K)^ab`. -/
theorem map_restrictNormalHom_map_restrictScalarsHom_decompositionRestrict
    {L : Type*} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [FiniteDimensional F L]
    [Normal F L]
    {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M] [Normal K M] (f : M →ₐ[K] L)
    (x : Field.absoluteGaloisGroupAbelianization F) :
    Group.Abelianization.map f.restrictNormalHom
        (Group.Abelianization.map (AlgEquiv.restrictScalarsHom K)
          (decompositionRestrict F F L x)) =
      decompositionRestrict K F M x := by
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective x
  let j : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hj := decompositionRestrict_mk_eq_restrictNormalHom j τ
  rw [show (QuotientGroup.mk τ : Field.absoluteGaloisGroupAbelianization F) = (τ : _) from rfl,
    hj, Group.Abelianization.map_of, Group.Abelianization.map_of]
  refine (decompositionRestrict_mk ((j.restrictScalars K).comp f) τ _ fun y ↦ ?_).symm
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictNormalHom_commutes,
    AlgEquiv.restrictScalarsHom_apply, AlgHom.restrictScalars_apply, AlgEquiv.restrictScalars_apply,
    AlgHom.restrictNormalHom_commutes]
  rfl

end Restrict

variable {K : Type} [Field K] [NumberField K] {F : Type} [Field F] [NumberField F] [Algebra K F]

/-- In a tower `K ⊆ F ⊆ L` with `L/K` finite Galois and `f : M →ₐ[K] L` from a finite normal `M/K`,
the Artin symbol of `M/K` at `N_{F/K}(c)` is the restriction to `M` of the absolute Artin symbol of
`c ∈ C_F`. -/
theorem globalArtinMap_ideleClassNormMap_of_le
    (L : Type) [Field L] [NumberField L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [IsGalois K L] [IsGalois F L]
    {M : Type} [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (f : M →ₐ[K] L)
    (c : IdeleClassGroup (𝓞 F) F) :
    (globalArtinMap K M IsSepClosed.lift (.ofMul (ideleClassNormMap K F c))).toMul =
      decompositionRestrict K F M (absoluteGlobalArtinMap F c) := by
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have h := congrArg (fun x ↦ Group.Abelianization.map f.restrictNormalHom x.toMul)
    (globalArtinMap_ideleClassNormMap (K := K) (E := F) (L := L) IsSepClosed.lift
      IsSepClosed.lift c)
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul] at h
  rw [← decompositionRestrict_absoluteGlobalArtinMap_apply,
    ← decompositionRestrict_absoluteGlobalArtinMap_apply] at h
  rw [map_restrictNormalHom_map_restrictScalarsHom_decompositionRestrict,
    ← MonoidHom.comp_apply, decompositionRestrict_comp] at h
  rw [← decompositionRestrict_absoluteGlobalArtinMap_apply, h]

variable (K F) in
/-- A finite extension `F/K` and a finite extension `M/K` of number fields lie in a common number
field `L` that is Galois over `K` and over `F`. -/
theorem exists_isGalois_tower (M : Type) [Field M] [NumberField M] [Algebra K M] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Algebra F L)
      (_ : IsScalarTower K F L) (_ : IsGalois K L) (_ : IsGalois F L), Nonempty (M →ₐ[K] L) := by
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  let Ω := AlgebraicClosure F
  let iF : F →ₐ[K] Ω := IsScalarTower.toAlgHom K F Ω
  let iM : M →ₐ[K] Ω := IsAlgClosed.lift
  let E₀ : IntermediateField K Ω := iF.fieldRange ⊔ iM.fieldRange
  have : FiniteDimensional K iF.fieldRange := iF.toLinearMap.finiteDimensional_range
  have : FiniteDimensional K iM.fieldRange := iM.toLinearMap.finiteDimensional_range
  have : Normal K Ω := inferInstance
  let L₀ := IntermediateField.normalClosure K E₀ Ω
  have hE : E₀ ≤ L₀ := IntermediateField.le_normalClosure E₀
  have hF : ∀ x : F, algebraMap F Ω x ∈ L₀ := fun x ↦ hE (le_sup_left (a := iF.fieldRange)
    (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩))
  have hM : iM.fieldRange ≤ L₀ := le_sup_right.trans hE
  let : Algebra F L₀ := ((algebraMap F Ω).codRestrict L₀ hF).toAlgebra
  have : IsScalarTower K F L₀ := IsScalarTower.of_algebraMap_eq fun k ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K F Ω k)
  have : IsGalois K L₀ := ⟨⟩
  have : IsGalois F L₀ := IsGalois.tower_top_of_isGalois K F L₀
  have : NumberField L₀ := NumberField.of_module_finite K L₀
  exact ⟨L₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨(IntermediateField.inclusion hM).comp (AlgEquiv.ofInjectiveField iM).toAlgHom⟩⟩

/-- **Norm functoriality of the absolute global Artin map.** For a finite extension `F/K` of
number fields, with algebraic closures compatibly embedded, and `σ ∈ G_F` representing the
absolute Artin symbol of `c ∈ C_F`, the absolute Artin symbol of `N_{F/K}(c)` is represented by
the image of `σ` in `G_K`. -/
theorem absoluteGlobalArtinMap_ideleClassNormMap
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (c : IdeleClassGroup (𝓞 F) F) (σ : Field.absoluteGaloisGroup F)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) = absoluteGlobalArtinMap F c) :
    absoluteGlobalArtinMap K (ideleClassNormMap K F c) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K F σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  refine absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict _ σ fun M _ _ _ _ ↦ ?_
  obtain ⟨L, _, _, _, _, _, _, _, ⟨f⟩⟩ := exists_isGalois_tower K F M
  rw [hσ]
  exact globalArtinMap_ideleClassNormMap_of_le L f c

/-- **Norm functoriality of the global Artin map on finite ideles.** For a finite extension `F/K`
of number fields, with algebraic closures compatibly embedded, and `σ ∈ G_F` representing
`Art_F(a)` for a finite idele `a` of `F`, the Artin symbol `Art_K(N_{F/K} a)` is represented by
the image of `σ` in `G_K`. -/
theorem finiteIdeleArtinMap_unitsMap_finiteAdeleNorm
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (a : (FiniteAdeleRing (𝓞 F) F)ˣ) (σ : Field.absoluteGaloisGroup F)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) = finiteIdeleArtinMap F a) :
    finiteIdeleArtinMap K (Units.map (finiteAdeleNorm K F) a) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K F σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  rw [finiteIdeleArtinMap_apply] at hσ ⊢
  have h := absoluteGlobalArtinMap_ideleClassNormMap (K := K)
    (IdeleGroup.ofFiniteIdele (𝓞 F) F a : IdeleClassGroup (𝓞 F) F) σ⁻¹ (by
      rw [← inv_inv (absoluteGlobalArtinMap F _), ← hσ]
      rfl)
  rw [ideleClassNormMap_mk, Units.ideleNormMap_ofFiniteIdele] at h
  rw [h, map_inv]
  rfl

end TauCeti.ClassFieldTheory
