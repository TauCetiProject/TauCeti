/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AbelianRestriction
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Norm
import TauCeti.FieldTheory.Normal.Closure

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
(`NumberField.IdeleClassGroup.absoluteGlobalArtinMap_ideleClassNormMap`, stated for a
representative `σ ∈ G_F` of `Art_F c`). The same holds for the global Artin maps on finite ideles,
with the finite adele norm (`Units.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm`).

An element of `G_K^ab` is determined by its restrictions to the finite abelian extensions `M/K`
(`absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict`). Given `M`, put `F` and `M` into a
number field `L` that is Galois over `K` (`TauCeti.exists_isGalois_tower`, the normal closure of
the compositum in `Fᵃˡᵍ`). In `Gal(L/K)^ab` the finite form of the statement holds
(`globalArtinMap_ideleClassNormMap`), and restricting it to `M`
(`AlgHom.map_restrictNormalHom_map_restrictScalarsHom_decompositionRestrict`) gives the statement
at `M` (`NumberField.IdeleClassGroup.globalArtinMap_ideleClassNormMap_eq_decompositionRestrict`).

## Main results

* `NumberField.IdeleClassGroup.absoluteGlobalArtinMap_ideleClassNormMap`: the absolute Artin symbol
  of `N_{F/K}(c)` is the image in `G_K^ab` of the absolute Artin symbol of `c`.
* `Units.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm`: the same for the global Artin maps on
  finite ideles.
* `Units.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm_of_isAlgClosed`: the same for automorphisms of
  an algebraically closed extension of `F`, for example `ℂ`.
* `NumberField.IdeleClassGroup.globalArtinMap_ideleClassNormMap_eq_decompositionRestrict`: the same
  for the Artin symbol of a finite Galois extension `M/K`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, Proposition 5.2 (functoriality of the
  global reciprocity map).
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {F : Type} [Field F] [NumberField F] [Algebra K F]

/-- `NumberField.IdeleClassGroup.globalArtinMap_ideleClassNormMap_eq_decompositionRestrict`,
through a field `L` Galois over `K` and over `F` that receives `M`. -/
private theorem globalArtinMap_ideleClassNormMap_of_algHom
    (L : Type) [Field L] [NumberField L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [IsGalois K L] [IsGalois F L]
    {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (f : M →ₐ[K] L)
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
  rw [f.map_restrictNormalHom_map_restrictScalarsHom_decompositionRestrict,
    ← MonoidHom.comp_apply, decompositionRestrict_comp] at h
  rw [← decompositionRestrict_absoluteGlobalArtinMap_apply, h]

/-- For a finite extension `F/K` of number fields and a finite Galois extension `M/K`, the Artin
symbol of `M/K` at `N_{F/K}(c)` is the restriction to `M` of the absolute Artin symbol of
`c ∈ C_F`. -/
theorem _root_.NumberField.IdeleClassGroup.globalArtinMap_ideleClassNormMap_eq_decompositionRestrict
    {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (c : IdeleClassGroup (𝓞 F) F) :
    (globalArtinMap K M IsSepClosed.lift (.ofMul (ideleClassNormMap K F c))).toMul =
      decompositionRestrict K F M (absoluteGlobalArtinMap F c) := by
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  obtain ⟨L, _, _, _, _, _, _, _, ⟨f⟩⟩ := exists_isGalois_tower K F M
  have : NumberField L := NumberField.of_module_finite K L
  exact globalArtinMap_ideleClassNormMap_of_algHom L f c

/-- **Norm functoriality of the absolute global Artin map.** For a finite extension `F/K` of
number fields, with algebraic closures compatibly embedded, and `σ ∈ G_F` representing the
absolute Artin symbol of `c ∈ C_F`, the absolute Artin symbol of `N_{F/K}(c)` is represented by
the image of `σ` in `G_K`. -/
theorem _root_.NumberField.IdeleClassGroup.absoluteGlobalArtinMap_ideleClassNormMap
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (c : IdeleClassGroup (𝓞 F) F) (σ : Field.absoluteGaloisGroup F)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) = absoluteGlobalArtinMap F c) :
    absoluteGlobalArtinMap K (ideleClassNormMap K F c) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K F σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  refine absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict _ σ fun M _ _ _ _ ↦ ?_
  rw [hσ]
  exact c.globalArtinMap_ideleClassNormMap_eq_decompositionRestrict

/-- **Norm functoriality of the global Artin map on finite ideles.** For a finite extension `F/K`
of number fields, with algebraic closures compatibly embedded, and `σ ∈ G_F` representing
`Art_F(a)` for a finite idele `a` of `F`, the Artin symbol `Art_K(N_{F/K} a)` is represented by
the image of `σ` in `G_K`. -/
theorem _root_.Units.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (a : (FiniteAdeleRing (𝓞 F) F)ˣ) (σ : Field.absoluteGaloisGroup F)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) = finiteIdeleArtinMap F a) :
    finiteIdeleArtinMap K (Units.map (finiteAdeleNorm K F) a) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K F σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  rw [finiteIdeleArtinMap_apply] at hσ ⊢
  have h := IdeleClassGroup.absoluteGlobalArtinMap_ideleClassNormMap (K := K)
    (IdeleGroup.ofFiniteIdele (𝓞 F) F a : IdeleClassGroup (𝓞 F) F) σ⁻¹ (by
      rw [← inv_inv (absoluteGlobalArtinMap F _), ← hσ]
      exact QuotientGroup.mk_inv _ _)
  rw [ideleClassNormMap_mk, Units.ideleNormMap_ofFiniteIdele] at h
  rw [h, map_inv, QuotientGroup.mk_inv, inv_inv]

/-- **Norm functoriality of the global Artin map, in an algebraically closed field.** Let `F/K` be a
finite extension of number fields and `M` an algebraically closed extension of `F`, for example
`M = ℂ`. If the finite idele `a` of `F` has the Artin symbol of `σ ∈ Gal(M/F)`, then `N_{F/K} a` has
the Artin symbol of `σ` as an automorphism over `K`. -/
theorem _root_.Units.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm_of_isAlgClosed
    {M : Type*} [Field M] [IsAlgClosed M] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    (a : (FiniteAdeleRing (𝓞 F) F)ˣ) {σ : Gal(M/F)}
    (hσ : absoluteGaloisGroupAbelianizationRestrict F M σ = finiteIdeleArtinMap F a) :
    finiteIdeleArtinMap K (Units.map (finiteAdeleNorm K F) a) =
      absoluteGaloisGroupAbelianizationRestrict K M (σ.restrictScalars K) := by
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure F) := i.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_surjective (finiteIdeleArtinMap F a)
  rw [σ.absoluteGaloisGroupAbelianizationRestrict_restrictScalars, hσ,
    a.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm ρ hρ, ← hρ]
  exact (TopologicalAbelianization.map_mk _ _ ρ).symm

end TauCeti.ClassFieldTheory
