/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.TensorProduct
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.FieldTheory.Finite.Card
import TauCeti.AlgebraicGeometry.Frobenius.FiniteField
import TauCeti.AlgebraicGeometry.Frobenius.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-!
# Frobenius endomorphisms of abelian varieties

For an abelian variety over a finite field, `frobenius` packages the commutative
group scheme map `Scheme.qPowerFrobeniusCommGrpHom` in the endomorphism ring.
As for `AbelianScheme.frobenius`, this is the power indexed by the size of the
base field, so it commutes with every homomorphism over that field.

* `frobenius_naturality` applies in particular to isogenies and product projections.
* `frobenius_mem_center` and `one_tmul_frobenius_mem_center` give centrality
  integrally and after extending scalars, including to the rational endomorphism algebra.
* `frobenius_prod` identifies the two components of Frobenius on a product.
* `frobenius_baseChange` relates Frobenius over a finite extension to the corresponding
  power of the original endomorphism.
* `isIsogeny_frobenius` and `deg_frobenius` give an isogeny of degree `(Nat.card K) ^ g`
  in dimension `g`, using the rank of the iterated relative Frobenius.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] [Finite K] (A B : AbelianVariety K)

local instance : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩

/-- The endomorphism raising functions to the power `Nat.card K`. -/
noncomputable def frobenius : End A :=
  End.ofHom (InducedCategory.homMk (Scheme.qPowerFrobeniusCommGrpHom K _
    (FiniteField.natCard_eq_ringChar_pow_log K) (CommGrp.mk A.toOver)))

/-- The underlying commutative group scheme homomorphism is the power Frobenius. -/
@[simp]
lemma frobenius_toHom_hom :
    A.frobenius.toHom.hom = Scheme.qPowerFrobeniusCommGrpHom K _
      (FiniteField.natCard_eq_ringChar_pow_log K) (CommGrp.mk A.toOver) := by
  rw [frobenius, End.toHom_ofHom]
  -- Projecting the induced morphism recovers the argument of homMk.
  rfl

/-- Forgetting to schemes over the base field recovers the power Frobenius. -/
@[simp]
lemma frobenius_toOverHom :
    Hom.toOverHom A.frobenius.toHom =
      Scheme.qPowerFrobeniusOver K _ (FiniteField.natCard_eq_ringChar_pow_log K) A.toOver := by
  rw [toOverHom_eq_forget₂Grp_map, frobenius_toHom_hom]
  exact Scheme.qPowerFrobeniusCommGrpHom_hom_hom_hom K _
    (FiniteField.natCard_eq_ringChar_pow_log K) (CommGrp.mk A.toOver)

/-- The underlying scheme endomorphism is the absolute Frobenius iterated
`a` times whenever the base field has order `p ^ a`. -/
lemma frobenius_toSchemeHom {p a : ℕ} [Fact p.Prime] [CharP K p] (ha : Nat.card K = p ^ a) :
    Hom.toSchemeHom A.frobenius.toHom = Scheme.qPowerFrobenius K A.toOver.hom a ha := by
  have hp := ringChar.eq K p
  subst p
  have he := Nat.pow_right_injective (CharP.prime_ringChar K).one_lt
    ((FiniteField.natCard_eq_ringChar_pow_log K).symm.trans ha)
  subst a
  rw [Hom.toSchemeHom, frobenius_toOverHom, Scheme.qPowerFrobeniusOver_left]

/-- Every homomorphism over the base field intertwines the two Frobenius maps. -/
@[reassoc]
lemma frobenius_naturality {A B : AbelianVariety K} (f : A ⟶ B) :
    A.frobenius.toHom ≫ f = f ≫ B.frobenius.toHom := by
  apply InducedCategory.hom_ext
  -- Composition in the induced category projects to group scheme composition.
  change A.frobenius.toHom.hom ≫ f.hom = f.hom ≫ B.frobenius.toHom.hom
  rw [frobenius_toHom_hom, frobenius_toHom_hom]
  exact Scheme.qPowerFrobeniusCommGrpHom_naturality K _
    (FiniteField.natCard_eq_ringChar_pow_log K) f.hom

/-- Frobenius is central in the integral endomorphism ring. -/
theorem frobenius_mem_center : A.frobenius ∈ Subalgebra.center ℤ (End A) := by
  refine Subalgebra.mem_center_iff.mpr fun x ↦ End.toHom_injective ?_
  rw [End.toHom_mul, End.toHom_mul, frobenius_naturality]

/-- Frobenius remains central after scalar extension, in particular over `ℚ`. -/
theorem one_tmul_frobenius_mem_center (R : Type*) [CommRing R] :
    (1 : R) ⊗ₜ[ℤ] A.frobenius ∈ Subalgebra.center R (R ⊗[ℤ] End A) := by
  apply Subalgebra.mem_center_iff.mpr
  exact Subalgebra.mem_center_iff.mp (Algebra.TensorProduct.includeRight_map_center_le ℤ R
    (End A) (Subalgebra.mem_map.mpr ⟨A.frobenius, A.frobenius_mem_center,
      Algebra.TensorProduct.includeRight_apply A.frobenius⟩))

/-- Transport along an isomorphism preserves Frobenius. -/
@[simp]
lemma End.congr_frobenius {A B : AbelianVariety K} (e : A ≅ B) :
    End.congr e A.frobenius = B.frobenius := by
  apply End.toHom_injective
  rw [End.toHom_congr, frobenius_naturality, e.inv_hom_id_assoc]

/-- Frobenius acts componentwise on a binary product. -/
theorem frobenius_prod :
    (prod A B).frobenius = End.ofHom (prod.lift (prod.fst A B ≫ A.frobenius.toHom)
      (prod.snd A B ≫ B.frobenius.toHom)) := by
  apply End.toHom_injective
  rw [End.toHom_ofHom]
  apply prod.hom_ext <;> simp only [prod.lift_fst, prod.lift_snd, frobenius_naturality]

/-- Frobenius is a finite surjective homomorphism, including in dimension zero. -/
theorem isIsogeny_frobenius : IsIsogeny A.frobenius.toHom := by
  have h : IsUniversalHomeomorphism (Hom.toSchemeHom A.frobenius.toHom) := by
    rw [frobenius_toSchemeHom A (FiniteField.natCard_eq_ringChar_pow_log K),
      Scheme.qPowerFrobenius_eq_iterated]
    infer_instance
  exact (isIsogeny_iff _).mpr
    ⟨(IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
      ⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- On schemes, the `n`-th power in the endomorphism ring is the `a * n`-fold
absolute Frobenius when the field has order `p ^ a`. -/
theorem frobenius_pow_toSchemeHom {p a : ℕ} [Fact p.Prime] [CharP K p]
    (ha : Nat.card K = p ^ a) (n : ℕ) :
    Hom.toSchemeHom (A.frobenius ^ n).toHom =
      A.toScheme.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom A.toOver.hom
        (Scheme.natCast_spec_eq_zero (CommRingCat.of K))) (a * n) := by
  have h : Hom.toOverHom A.frobenius.toHom = Scheme.qPowerFrobeniusOver K a ha A.toOver := by
    apply Over.OverMorphism.ext
    rw [Scheme.qPowerFrobeniusOver_left]
    exact frobenius_toSchemeHom A ha
  rw [Hom.toSchemeHom, End.toOverHom_pow, h, Scheme.qPowerFrobeniusOver_pow_asHom_left]

/-- Over any finite extension the new Frobenius is the power of the base-changed
Frobenius indexed by the extension degree. -/
theorem frobenius_baseChange (L : Type u) [Field L] [Algebra K L] [Finite L] :
    (A.baseChange L).frobenius = End.baseChange A L A.frobenius ^ Module.finrank K L := by
  have : Module.Finite K L := .of_finite
  have : CharP L (ringChar K) := charP_of_injective_algebraMap (algebraMap K L).injective _
  have hK := FiniteField.natCard_eq_ringChar_pow_log K
  have hL : Nat.card L = ringChar K ^ (Nat.log (ringChar K) (Nat.card K) *
      Module.finrank K L) := by
    rw [Module.natCard_eq_pow_finrank (K := K), pow_mul, ← hK]
  rw [← map_pow]
  apply End.toHom_injective
  apply Hom.ext
  apply (isPullback_baseChangeπ A L).hom_ext
  · rw [End.toHom_baseChange, (isPullback_toSchemeHom_baseChange _ L).w,
      frobenius_pow_toSchemeHom A hK, frobenius_toSchemeHom _ hL,
      Scheme.qPowerFrobenius_eq_iterated]
    exact Scheme.iterateFrobenius_naturality _ _ _ _
  · rw [Hom.toSchemeHom_comp_hom, Hom.toSchemeHom_comp_hom]

/-- On an abelian variety of dimension `g` over a field with `q` elements,
Frobenius has degree `q ^ g`. -/
theorem deg_frobenius {g : ℕ} (hg : A.dim = g) :
    deg A.frobenius.toHom = Nat.card K ^ g := by
  have : SmoothOfRelativeDimension g A.toOver.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom hg
  have hK := FiniteField.natCard_eq_ringChar_pow_log K
  let e := A.toOver.hom.qPowerFrobeniusTwistIso (ringChar K) _ hK
  -- Evaluate the constant rank at a point in the image of the twist isomorphism.
  rw [deg_eq_finrank A.isIsogeny_frobenius (e.hom (e.inv A.zeroPoint))]
  rw [frobenius_toSchemeHom A hK,
    ← Scheme.Hom.iterateRelativeFrobenius_qPowerFrobeniusTwistIso_hom]
  rw [Scheme.Hom.finrank_comp_right_of_isIso,
    Scheme.Hom.finrank_iterateRelativeFrobenius_of_smoothOfRelativeDimension _ _ _ _ g]
  rw [Nat.mul_comm g, pow_mul, ← hK]

end TauCeti.AlgebraicGeometry.AbelianVariety
