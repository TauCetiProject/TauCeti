/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient.ClassSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.NormOneVectors
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralWitt

/-!
# The class sum of the norm-one vectors of the standard lattices

Let `E` be a CM field, `G_f` the finite adelic unitary group of rank `n`, `Γ` the image in `G_f`
of the rational unitary group of the standard space `I_n`, `K₀ = G_f ∩ GL_n(Ô)`, and
`mass(n) = S_{Γ,K₀}(1)` the mass of the standard genus (`TauCeti.standardGenusMass E n`). This file
proves, when `E` contains a primitive fourth and a primitive seventh root of unity, that in rank
`j + 1` the class sum over `Γ \ G_f / K₀` of the number of norm-one vectors of the lattice of `g`
is `mass(j)`.

Under the same root-of-unity hypotheses, the norm-one vectors of the lattice of `g` map onto
`Γ e ∩ g K₀ e` in `𝔸_f^n`, for a standard basis vector `e`, by Witt's theorem over `E` and over
`Ô` (`TauCeti.exists_mem_integralAdelicUnitaryGroup_smul_single_eq`). The stabiliser of the last
basis vector of `E^{j+1}` is the image of the block embedding `a ↦ diag(a, 1)` of the group of
rank `j`, and `diag(a, 1)` is rational, or integral, exactly when `a` is; unfolding the class sum
along the orbit (`TauCeti.doubleCosetClassSum_ncard_orbit_inter`) gives the mass in rank `j`.

## Main results

* `TauCeti.FramedHermitianSpace.image_normOneVectors_standard_eq_orbit_inter`: when `E` contains
  a primitive fourth and seventh root of unity, the image in `𝔸_f^n` of the norm-one vectors of
  the lattice of `g` is `Γ e ∩ g K₀ e`.
* `TauCeti.doubleCosetClassSum_ncard_normOneVectors_standard_eq_orbitMass`,
  `TauCeti.doubleCosetClassSum_ncard_normOneVectors_standard`: the class sum of the number of
  norm-one vectors in rank `j + 1` is the mass in rank `j`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Mass.lean`, declarations `New.mem_stdRatPoints_iff`, `New.mass_pos`,
`New.image_normOneLatticeVectors_eq_orbit_inter` and `New.classSum_card_norm_one_eq_mass`. The
first two now live in `UnitaryGroup/AdelicFrame.lean` and `DefiniteQuotient/ClassSum.lean`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField MulAction
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace FramedHermitianSpace

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The norm-one vectors as an orbit intersection.** Let `E` contain a primitive fourth and a
primitive seventh root of unity, and let `e` be a standard basis vector. The norm-one vectors of
the lattice of `g` are carried by `E^n → 𝔸_f^n` onto `Γ e ∩ g K₀ e`, for the rational points `Γ`
of the standard space and the integral subgroup `K₀`. -/
theorem image_normOneVectors_standard_eq_orbit_inter {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (i₀ : κ) (g : finiteAdelicUnitaryGroup E κ) :
    (algebraMap E 𝔸ᶠ[E] ∘ ·) '' (standard E κ).normOneVectors g =
      orbit (standard E κ).finiteRationalPoints (Pi.single i₀ 1 : κ → 𝔸ᶠ[E]) ∩
        g • orbit (integralAdelicUnitaryGroup E κ) (Pi.single i₀ 1 : κ → 𝔸ᶠ[E]) := by
  set f := algebraMap E 𝔸ᶠ[E]
  have hfe : f ∘ (Pi.single i₀ 1 : κ → E) = Pi.single i₀ 1 :=
    funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]
  have hemb (γ : unitaryGroupOf (standard E κ).gram) (y : κ → E) :
      (standard E κ).finiteRationalEmbedding γ • (f ∘ y) =
        f ∘ (((γ : GL κ E) : Matrix κ κ E) *ᵥ y) := by
    ext i
    simp [Subgroup.smul_def, Units.smul_def, RingHom.map_mulVec, f]
  ext y
  rw [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_normOneVectors_standard_iff] at hy
    -- Witt over `E` moves `e` to `y`, and Witt over `Ô` moves `e` to `g⁻¹ y`.
    obtain ⟨u, hu⟩ := unitaryGroupOf.exists_mulVec_eq_of_eq_of_ne_zero (A := (standard E κ).gram)
      (by rw [gram_standard]; exact isHermitian_one) (x := y) (y := Pi.single i₀ 1)
      (by simp [hy.1]) (by simp)
    refine ⟨⟨⟨_, by rw [finiteRationalPoints_def]; exact ⟨u, rfl⟩⟩, by
      beta_reduce
      rw [Subgroup.mk_smul, ← hfe, hemb, hu]⟩, ?_⟩
    have hy1 : star (f ∘ y) ⬝ᵥ (f ∘ y) = 1 := by
      have hstar : f ∘ star y = star (f ∘ y) := funext fun i ↦ algebraMap_star_comm (y i)
      rw [← hstar, ← RingHom.map_dotProduct, hy.1, map_one]
    refine exists_mem_integralAdelicUnitaryGroup_smul_single_eq h₄ h₇ i₀ hy.2 ?_
    rw [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec,
      star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
        (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g⁻¹.property), hy1]
  · rintro ⟨⟨⟨_, hγ⟩, rfl⟩, ⟨⟨k, hk⟩, hke⟩⟩
    rw [finiteRationalPoints_def] at hγ
    obtain ⟨u, rfl⟩ := hγ
    beta_reduce
    rw [Subgroup.mk_smul, ← hfe, hemb]
    refine ⟨((u : GL κ E) : Matrix κ κ E) *ᵥ Pi.single i₀ 1, ?_, rfl⟩
    have hu := (mem_unitaryGroupOf_iff_forall_dotProduct.1 u.property) (Pi.single i₀ 1)
      (Pi.single i₀ 1)
    rw [mem_normOneVectors_standard_iff]
    refine ⟨by simpa using hu, fun i ↦ ?_⟩
    -- `g⁻¹ y` is the column `k e` of `k ∈ K₀`.
    have hke' : (k : finiteAdelicUnitaryGroup E κ) • (Pi.single i₀ 1 : κ → 𝔸ᶠ[E]) =
        g⁻¹ • ((standard E κ).finiteRationalEmbedding u • (f ∘ Pi.single i₀ 1)) := by
      simpa only [hfe, Subgroup.smul_def, Subgroup.coe_mk] using hke
    simp only [hemb, Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, Subgroup.coe_inv] at hke'
    rw [← hke', mulVec_single_one, col_apply]
    exact mem_integralAdelicUnitaryGroup_iff.1 hk i i₀

end FramedHermitianSpace

/-! ### The block embedding of the group of rank `j` -/

section Block

open FramedHermitianSpace

variable (E ι) in
/-- The block embedding `a ↦ diag(a, 1)` of `G_f` in rank `n` into `G_f` in rank `n + 1`. -/
private def blockInl :
    finiteAdelicUnitaryGroup E ι →* finiteAdelicUnitaryGroup E (ι ⊕ Unit) :=
  MonoidHom.codRestrict ((fromBlocksGL.comp (MonoidHom.inl _ _)).comp
    (finiteAdelicUnitaryGroup E ι).subtype) _ fun g ↦ by
    have h : fromBlocksGL ((g : GL ι 𝔸ᶠ[E]), (1 : GL Unit 𝔸ᶠ[E])) ∈ unitaryGroupOf
        (fromBlocks (1 : Matrix ι ι 𝔸ᶠ[E]) 0 0 (1 : Matrix Unit Unit 𝔸ᶠ[E])) :=
      fromBlocksGL_mem_unitaryGroupOf_iff.2 ⟨unitaryGroupOf_one.ge g.property, one_mem _⟩
    rw [fromBlocks_one] at h
    exact unitaryGroupOf_one.le h

private theorem coe_blockInl (g : finiteAdelicUnitaryGroup E ι) :
    ((blockInl E ι g : finiteAdelicUnitaryGroup E (ι ⊕ Unit)) : GL (ι ⊕ Unit) 𝔸ᶠ[E]) =
      fromBlocksGL ((g : GL ι 𝔸ᶠ[E]), 1) :=
  rfl

private theorem blockInl_injective : Function.Injective (blockInl E ι) := fun _ _ hgh ↦
  Subtype.ext (congrArg Prod.fst (fromBlocksGL_injective (congrArg Subtype.val hgh)))

/-- The stabiliser of the last basis vector is the image of the block embedding. -/
private theorem stabilizer_eq_range_blockInl :
    stabilizer (finiteAdelicUnitaryGroup E (ι ⊕ Unit))
      (Pi.single (Sum.inr ()) 1 : ι ⊕ Unit → 𝔸ᶠ[E]) = (blockInl E ι).range := by
  ext g
  have hA : (g : GL (ι ⊕ Unit) 𝔸ᶠ[E]) ∈
      unitaryGroupOf (fromBlocks (1 : Matrix ι ι 𝔸ᶠ[E]) 0 0 (1 : Matrix Unit Unit 𝔸ᶠ[E])) := by
    rw [fromBlocks_one]
    exact unitaryGroupOf_one.ge g.property
  rw [mem_stabilizer_iff, Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, mulVec_single_one]
  have hcol : ((g : GL (ι ⊕ Unit) 𝔸ᶠ[E]) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) 𝔸ᶠ[E]).col
      (Sum.inr ()) = Pi.single (Sum.inr ()) 1 ↔
      ((g : GL (ι ⊕ Unit) 𝔸ᶠ[E]) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) 𝔸ᶠ[E]).toCols₂ =
        fromRows 0 1 := by
    simp [← Matrix.ext_iff, funext_iff, Pi.single_apply, Unique.forall_iff]
  rw [hcol, ← unitaryGroupOf.mem_range_fromBlocksInl_iff (g := ⟨_, hA⟩) isRegular_one.left]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, unitaryGroupOf_one.le a.property⟩,
      Subtype.ext ((unitaryGroupOf.coe_fromBlocksInl a).symm.trans (congrArg Subtype.val ha))⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, unitaryGroupOf_one.ge a.property⟩,
      Subtype.ext (unitaryGroupOf.coe_fromBlocksInl _)⟩

private theorem comap_blockInl_finiteRationalPoints :
    (standard E (ι ⊕ Unit)).finiteRationalPoints.comap (blockInl E ι) =
      (standard E ι).finiteRationalPoints := by
  ext g
  simp [mem_finiteRationalPoints_standard_iff, coe_blockInl, -RingHom.mem_range', zero_mem,
    one_mem]

private theorem comap_blockInl_integralAdelicUnitaryGroup :
    (integralAdelicUnitaryGroup E (ι ⊕ Unit)).comap (blockInl E ι) =
      integralAdelicUnitaryGroup E ι := by
  ext g
  simp [mem_integralAdelicUnitaryGroup_iff, coe_blockInl, zero_mem, one_mem]

end Block

/-! ### The class sum of the norm-one vectors -/

open FramedHermitianSpace in
/-- **The class sum of the norm-one vectors is the mass in one rank lower.** Let `E` contain a
primitive fourth and a primitive seventh root of unity. In rank `n + 1`, with basis `ι ⊕ Unit`,
the class sum over `Γ \ G_f / K₀` of the number of norm-one vectors of the lattice of `g` is the
mass of the orbits of `K₀` on `G_f ⧸ Γ` in rank `n`. -/
theorem doubleCosetClassSum_ncard_normOneVectors_standard_eq_orbitMass {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) :
    doubleCosetClassSum (standard E (ι ⊕ Unit)).finiteRationalPoints
        (integralAdelicUnitaryGroup E (ι ⊕ Unit))
        (fun g ↦ (((standard E (ι ⊕ Unit)).normOneVectors g).ncard : ℚ)) =
      orbitMass (integralAdelicUnitaryGroup E ι)
        (finiteAdelicUnitaryGroup E ι ⧸ (standard E ι).finiteRationalPoints) := by
  have hfin := (isUnitaryLevel_integralAdelicUnitaryGroup E ι).hasFiniteType_finiteRationalPoints
    (standard E ι)
  have hfin' := (isUnitaryLevel_integralAdelicUnitaryGroup E (ι ⊕ Unit))
    |>.hasFiniteType_finiteRationalPoints (standard E (ι ⊕ Unit))
  have : Finite (DoubleCoset.Quotient
      (((standard E (ι ⊕ Unit)).finiteRationalPoints.comap (blockInl E ι) :
        Subgroup (finiteAdelicUnitaryGroup E ι)) : Set (finiteAdelicUnitaryGroup E ι))
      ((integralAdelicUnitaryGroup E (ι ⊕ Unit)).comap (blockInl E ι))) := by
    rw [comap_blockInl_finiteRationalPoints, comap_blockInl_integralAdelicUnitaryGroup]
    exact hfin.finite_doubleCoset
  have h := doubleCosetClassSum_ncard_orbit_inter _ _ _ (blockInl E ι) blockInl_injective
    stabilizer_eq_range_blockInl fun _ ↦ hfin'.finite_mackeySubgroup _
  -- The intersection counted is the image of the norm-one vectors.
  have hinj : Function.Injective (algebraMap E 𝔸ᶠ[E] ∘ · : (ι ⊕ Unit → E) → _) :=
    (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E)).comp_left
  simp only [← image_normOneVectors_standard_eq_orbit_inter h₄ h₇,
    Set.ncard_image_of_injective _ hinj] at h
  rwa [comap_blockInl_finiteRationalPoints, comap_blockInl_integralAdelicUnitaryGroup] at h

/-- **The class sum of the norm-one vectors of the standard lattices.** Let `E` contain a
primitive fourth and a primitive seventh root of unity. In rank `j + 1`, the class sum over
`Γ \ G_f / K₀` of the number of norm-one vectors of the lattice of `g` is the mass `mass(j)` of
the standard genus in rank `j`. -/
theorem doubleCosetClassSum_ncard_normOneVectors_standard {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (j : ℕ) :
    doubleCosetClassSum (FramedHermitianSpace.standard E (Fin j ⊕ Unit)).finiteRationalPoints
        (integralAdelicUnitaryGroup E (Fin j ⊕ Unit))
        (fun g ↦ (((FramedHermitianSpace.standard E (Fin j ⊕ Unit)).normOneVectors g).ncard :
          ℚ)) =
      standardGenusMass E j := by
  rw [standardGenusMass_eq_orbitMass]
  exact doubleCosetClassSum_ncard_normOneVectors_standard_eq_orbitMass h₄ h₇

end TauCeti
