/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.Algebra.Group.Subgroup.Map
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Bianchi groups and their principal congruence subgroups

For a field `F` embedded in `ℂ`, `bianchi F ι` is the image of `SL(2, 𝓞 F)` in `PSL(2, ℂ)`.
For an ideal `I` of `𝓞 F`, `bianchiGamma F ι I` is the image of the kernel of reduction
`SL(2, 𝓞 F) → SL(2, 𝓞 F ⧸ I)`. It is normal in the Bianchi group by
`bianchiGamma_normal_subgroupOf_bianchi`.

These algebraic constructions require no degree or signature assumption. Their classical
geometric application is to imaginary quadratic fields. For `e : K ≃+* F`, the embedding
`ι.comp e.toRingHom` of `K` gives the same Bianchi group as `ι` on `F`. The corresponding levels
are related by `RingOfIntegers.mapRingEquiv e`.

The named imaginary quadratic fields are `GaussianField` and `EisensteinField`, modeled by the
fourth and third cyclotomic fields over `ℚ`. Their complex embeddings `gaussianEmbedding` and
`eisensteinEmbedding` are chosen via `IsAlgClosed.lift`. The chosen integral primitive roots
`gaussianI` and `eisensteinOmega` satisfy `gaussianI_sq` and `eisensteinOmega_sq_add_self_add_one`.

The congruence subgroup is defined using reduction in the special linear group. Over a quotient
ring the centre can contain scalars other than `±1`, so reduction in the projective special
linear group can have a larger kernel.
-/

public section

open Matrix NumberField
open scoped MatrixGroups

namespace TauCeti

/-- The Gaussian field `ℚ(i)`, modeled as the fourth cyclotomic field over `ℚ`. -/
abbrev GaussianField := CyclotomicField 4 ℚ

/-- The order-four cyclotomic structure on `GaussianField`, which instance search does not
find through `CyclotomicField.isCyclotomicExtension`. -/
instance : IsCyclotomicExtension {4} ℚ GaussianField :=
  CyclotomicField.isCyclotomicExtension 4 ℚ

/-- The chosen complex embedding of `GaussianField` given by `IsAlgClosed.lift`. -/
noncomputable def gaussianEmbedding : GaussianField →+* ℂ :=
  (IsAlgClosed.lift : GaussianField →ₐ[ℚ] ℂ).toRingHom

/-- Evaluating `gaussianEmbedding` uses the chosen `ℚ`-algebra homomorphism. -/
@[simp] theorem gaussianEmbedding_apply (x : GaussianField) :
    gaussianEmbedding x = (IsAlgClosed.lift : GaussianField →ₐ[ℚ] ℂ) x := by
  rw [gaussianEmbedding, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The chosen primitive fourth root of unity in the ring of integers of `GaussianField`. -/
noncomputable def gaussianI : 𝓞 GaussianField :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField).toInteger

/-- The image of `gaussianI` in `GaussianField` is the chosen cyclotomic generator. -/
@[simp] theorem coe_gaussianI :
    (gaussianI : GaussianField) = IsCyclotomicExtension.zeta 4 ℚ GaussianField := by
  rw [gaussianI, IsPrimitiveRoot.coe_toInteger]

/-- The distinguished Gaussian integer is a primitive fourth root of unity. -/
theorem isPrimitiveRoot_gaussianI : IsPrimitiveRoot gaussianI 4 := by
  rw [← IsPrimitiveRoot.map_iff_of_injective RingOfIntegers.coe_injective,
    ← RingOfIntegers.coe_eq_algebraMap, coe_gaussianI]
  exact IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField

/-- The Gaussian integer `gaussianI` squares to `-1`. -/
@[simp] theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  exact isPrimitiveRoot_gaussianI.sq_eq_neg_one

/-- The Eisenstein field `ℚ(ω)`, modeled as the third cyclotomic field over `ℚ`. -/
abbrev EisensteinField := CyclotomicField 3 ℚ

/-- The order-three cyclotomic structure on `EisensteinField`, which instance search does not
find through `CyclotomicField.isCyclotomicExtension`. -/
instance : IsCyclotomicExtension {3} ℚ EisensteinField :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-- The chosen complex embedding of `EisensteinField` given by `IsAlgClosed.lift`. -/
noncomputable def eisensteinEmbedding : EisensteinField →+* ℂ :=
  (IsAlgClosed.lift : EisensteinField →ₐ[ℚ] ℂ).toRingHom

/-- Evaluating `eisensteinEmbedding` uses the chosen `ℚ`-algebra homomorphism. -/
@[simp] theorem eisensteinEmbedding_apply (x : EisensteinField) :
    eisensteinEmbedding x = (IsAlgClosed.lift : EisensteinField →ₐ[ℚ] ℂ) x := by
  rw [eisensteinEmbedding, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The chosen primitive third root of unity in the ring of integers of `EisensteinField`. -/
noncomputable def eisensteinOmega : 𝓞 EisensteinField :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ EisensteinField).toInteger

/-- The image of `eisensteinOmega` in `EisensteinField` is the chosen cyclotomic generator. -/
@[simp] theorem coe_eisensteinOmega :
    (eisensteinOmega : EisensteinField) = IsCyclotomicExtension.zeta 3 ℚ EisensteinField := by
  rw [eisensteinOmega, IsPrimitiveRoot.coe_toInteger]

/-- The distinguished Eisenstein integer is a primitive third root of unity. -/
theorem isPrimitiveRoot_eisensteinOmega : IsPrimitiveRoot eisensteinOmega 3 := by
  rw [← IsPrimitiveRoot.map_iff_of_injective RingOfIntegers.coe_injective,
    ← RingOfIntegers.coe_eq_algebraMap, coe_eisensteinOmega]
  exact IsCyclotomicExtension.zeta_spec 3 ℚ EisensteinField

/-- The Eisenstein integer `eisensteinOmega` is a root of `X ^ 2 + X + 1`. -/
@[simp] theorem eisensteinOmega_sq_add_self_add_one :
    eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0 := calc
  _ = 1 + eisensteinOmega + eisensteinOmega ^ 2 := by ac_rfl
  _ = 0 := isPrimitiveRoot_eisensteinOmega.one_add_add_sq

variable (F : Type*) [Field F] (ι : F →+* ℂ)

/-- The homomorphism sending an integral special linear matrix to its complex projective class
via `SpecialLinear.projectiveMap`. -/
noncomputable def bianchiMap : SL(2, 𝓞 F) →* PSL(2, ℂ) :=
  (SpecialLinear.projectiveMap 2 (ι.comp (algebraMap (𝓞 F) F))).comp
    (QuotientGroup.mk' (Subgroup.center SL(2, 𝓞 F)))

/-- The Bianchi homomorphism is scalar extension to the complex numbers followed by the
projective quotient map. -/
theorem bianchiMap_def :
    bianchiMap F ι = (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
      (Matrix.SpecialLinearGroup.map (ι.comp (algebraMap (𝓞 F) F))) :=
  SpecialLinear.projectiveMap_comp_mk' 2 _

/-- The complex projective class of an integral special linear matrix is computed entrywise. -/
@[simp] theorem bianchiMap_apply (A : SL(2, 𝓞 F)) :
    bianchiMap F ι A =
      (Matrix.SpecialLinearGroup.map (ι.comp (algebraMap (𝓞 F) F)) A : PSL(2, ℂ)) := by
  rw [bianchiMap_def, MonoidHom.comp_apply, QuotientGroup.mk'_apply]

/-- The kernel of the Bianchi homomorphism is the center of the integral special linear group. -/
@[simp] theorem ker_bianchiMap : (bianchiMap F ι).ker = Subgroup.center SL(2, 𝓞 F) := by
  have hι : Function.Injective (ι.comp (algebraMap (𝓞 F) F)) := by
    simpa only [RingHom.coe_comp] using
      ι.injective.comp (RingOfIntegers.coe_injective (K := F))
  rw [bianchiMap_def, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  exact SpecialLinear.comap_center_map 2 _ hι

/-- The Bianchi group for the embedding `ι`: the image of `SL(2, 𝓞 F)` in `PSL(2, ℂ)`. -/
noncomputable def bianchi : Subgroup PSL(2, ℂ) :=
  (bianchiMap F ι).range

/-- The Bianchi group is the range of the homomorphism on integral matrices. -/
theorem bianchi_def : bianchi F ι = (bianchiMap F ι).range := (rfl)

/-- Membership in a Bianchi group is witnessed by an integral special linear matrix. -/
@[simp] theorem mem_bianchi_iff {g : PSL(2, ℂ)} :
    g ∈ bianchi F ι ↔ ∃ A : SL(2, 𝓞 F), bianchiMap F ι A = g := by
  rw [bianchi_def, MonoidHom.mem_range]

/-- The principal congruence subgroup of a Bianchi group, obtained from the kernel of reduction
in `SL(2, 𝓞 F)`. This definition also includes the zero and unit levels. -/
noncomputable def bianchiGamma (I : Ideal (𝓞 F)) : Subgroup PSL(2, ℂ) :=
  (Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker.map (bianchiMap F ι)

/-- The congruence subgroup is the image of the special linear reduction kernel. -/
theorem bianchiGamma_def (I : Ideal (𝓞 F)) :
    bianchiGamma F ι I =
      (Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker.map
        (bianchiMap F ι) := (rfl)

/-- A projective class is in the congruence subgroup exactly when it has an integral lift
reducing to the identity. -/
@[simp] theorem mem_bianchiGamma_iff {I : Ideal (𝓞 F)} {g : PSL(2, ℂ)} :
    g ∈ bianchiGamma F ι I ↔ ∃ A : SL(2, 𝓞 F),
      Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) A = 1 ∧ bianchiMap F ι A = g := by
  simp only [bianchiGamma_def, Subgroup.mem_map, MonoidHom.mem_ker]

/-- A projective class lies in the congruence subgroup exactly when it has an integral lift
congruent entrywise to the identity modulo the level ideal. -/
theorem mem_bianchiGamma_iff_exists_forall_sub_mem {I : Ideal (𝓞 F)} {g : PSL(2, ℂ)} :
    g ∈ bianchiGamma F ι I ↔ ∃ A : SL(2, 𝓞 F),
      (∀ i j, A i j - (1 : Matrix (Fin 2) (Fin 2) (𝓞 F)) i j ∈ I) ∧
        bianchiMap F ι A = g := by
  simp only [bianchiGamma_def, Subgroup.mem_map,
    Matrix.SpecialLinearGroup.mem_ker_map_quotientMk_iff]

/-- The class of a given integral matrix lies in the congruence subgroup exactly when that
matrix reduces to the identity matrix or its negative. -/
theorem bianchiMap_mem_bianchiGamma_iff (I : Ideal (𝓞 F)) (A : SL(2, 𝓞 F)) :
    bianchiMap F ι A ∈ bianchiGamma F ι I ↔
      Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) A = 1 ∨
        Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) A = -1 := by
  rw [← Subgroup.mem_comap, bianchiGamma_def, Subgroup.comap_map_eq, ker_bianchiMap,
    Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨B, hB, C, hC, rfl⟩
    rw [MonoidHom.mem_ker] at hB
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hC with rfl | rfl
    · exact Or.inl (by rwa [mul_one])
    · exact Or.inr (by rw [mul_neg_one, Matrix.SpecialLinearGroup.map_neg, hB])
  · rintro (h | h)
    · exact ⟨A, h, 1, Subgroup.one_mem _, mul_one _⟩
    · refine ⟨-A, ?_, -1, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr
        (.inr rfl), ?_⟩
      · rw [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.map_neg, h, neg_neg]
      · rw [mul_neg_one, neg_neg]

/-- The principal congruence subgroup is normal in its Bianchi group. -/
instance bianchiGamma_normal_subgroupOf_bianchi (I : Ideal (𝓞 F)) :
    ((bianchiGamma F ι I).subgroupOf (bianchi F ι)).Normal := by
  rw [bianchiGamma_def, bianchi_def]
  infer_instance

/-- Enlarging the level ideal enlarges the principal congruence subgroup. -/
theorem bianchiGamma_mono : Monotone (bianchiGamma F ι) := by
  intro I J h
  rw [bianchiGamma_def, bianchiGamma_def]
  exact Subgroup.map_mono (Matrix.SpecialLinearGroup.ker_map_quotientMk_mono h)

/-- The principal congruence subgroup at the zero ideal is trivial. -/
@[simp] theorem bianchiGamma_bot : bianchiGamma F ι ⊥ = ⊥ := by
  rw [bianchiGamma_def, Matrix.SpecialLinearGroup.ker_map_quotientMk_bot, Subgroup.map_bot]

/-- At the unit ideal every integral matrix satisfies the congruence condition. -/
@[simp] theorem bianchiGamma_top : bianchiGamma F ι ⊤ = bianchi F ι := by
  rw [bianchiGamma_def, Matrix.SpecialLinearGroup.ker_map_quotientMk_top, Subgroup.map_top,
    bianchi_def]

section ChangeOfField

variable {F} {K : Type*} [Field K]

/-- The Bianchi homomorphism for the composite embedding factors through the map on integral
special linear groups induced by `RingOfIntegers.mapRingHom`. -/
theorem bianchiMap_comp_ringHom (f : K →+* F) :
    bianchiMap K (ι.comp f) = (bianchiMap F ι).comp
      (Matrix.SpecialLinearGroup.map (RingOfIntegers.mapRingHom f)) := by
  simp only [bianchiMap_def, MonoidHom.comp_assoc, Matrix.SpecialLinearGroup.map_comp_map,
    RingHom.comp_assoc, RingOfIntegers.algebraMap_comp_mapRingHom]

/-- The Bianchi group is unchanged on replacing the field by an isomorphic field and composing
the embedding with that isomorphism. In particular it is invariant under field automorphisms. -/
theorem bianchi_comp_ringEquiv (e : K ≃+* F) :
    bianchi K (ι.comp e.toRingHom) = bianchi F ι := by
  rw [bianchi_def, bianchi_def, bianchiMap_comp_ringHom]
  apply MonoidHom.range_comp_of_surjective
  -- The forward map of this equivalence is scalar extension along `RingOfIntegers.mapRingHom e`.
  exact (Matrix.SpecialLinearGroup.mapEquiv (Fin 2) (RingOfIntegers.mapRingEquiv e)).surjective

/-- For `e : K ≃+* F`, the congruence subgroup at `I` for the embedding `ι.comp e.toRingHom`
equals the one for `ι` at the ideal mapped along `RingOfIntegers.mapRingEquiv e`.
For an automorphism this is the change-of-embedding formula. -/
theorem bianchiGamma_comp_ringEquiv (e : K ≃+* F) (I : Ideal (𝓞 K)) :
    bianchiGamma K (ι.comp e.toRingHom) I =
      bianchiGamma F ι (I.map (RingOfIntegers.mapRingEquiv e)) := by
  rw [bianchiGamma_def, bianchiGamma_def, bianchiMap_comp_ringHom, ← Subgroup.map_map]
  congr 1
  exact (RingOfIntegers.mapRingEquiv e).map_specialLinearGroup_ker_map_quotientMk I

end ChangeOfField

end TauCeti
