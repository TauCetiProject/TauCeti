/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.DiagonalizableHom
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
import Mathlib.RingTheory.FiniteStability
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Descent
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.CocharacterClass
import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Weight
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The Newton orbit space

Let `G` be an affine group of finite type over a field `k` and let `D` be the slope protorus. This
file defines the *Newton orbit space* `N(G)`, the set of the conjugacy classes of homomorphisms
`D → G` over the algebraic closure of `k` which are fixed by the Galois group of `k`.

It also shows that the conjugacy classes of homomorphisms `D → G` are the same over all
algebraically closed extensions of `k`. A homomorphism `ν : D → G` over an algebraically closed
field has a positive multiple which is a cocharacter, and every cocharacter is conjugate to one
with coefficients algebraic over `k`, so `ν` is conjugate to such a homomorphism as well. This is
how the conjugacy class of a homomorphism over the completed maximal unramified extension of a local
field, such as the Newton morphism of an isocrystal with `G`-structure, is compared with classes
over the algebraic closure.

## Main definitions

* `TauCeti.NewtonOrbitSpace k H`: the Newton orbit space `N(G)` of `G = Spec H`.
* `TauCeti.NewtonOrbitSpace.map`: functoriality in `G`.
* `TauCeti.NewtonOrbitSpace.ofHom`: the element given by a homomorphism `D → G` over `k`.

## Main results

* `TauCeti.SlopeProtorus.mapScalars_bijective`: the conjugacy classes of homomorphisms `D → G` do
  not change under an extension of algebraically closed fields.
* `TauCeti.NewtonOrbitSpace.ofHom_eq_ofHom_iff_of_isCentralPoint`: a central homomorphism over `k`
  is determined by its element of `N(G)`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* M. Rapoport, M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), §1.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

universe u

/-! ### Extensions of algebraically closed fields -/

namespace SlopeProtorus

/-- Conjugation commutes with regarding a cocharacter as a homomorphism from the slope protorus. -/
theorem character_comp_smul {k L H : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H] [HopfAlgebra k H] (q : ℚ) (g : GaloisPoints k H L)
    (l : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    (character L q).comp (g • l) = g • (character L q).comp l := by
  rw [GaloisPoints.smul_cocharacter_def, BialgHom.conjCocharacter_def,
    GaloisPoints.smul_diagonalizableHom_def, BialgHom.comp_assoc]

variable {k K M H : Type u} [Field k] [Field K] [IsAlgClosed K] [Algebra k K] [Field M]
  [IsAlgClosed M] [Algebra k M] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **Conjugacy classes of homomorphisms `D → G` have no moduli**: for an embedding `ι : K → M` of
algebraically closed extensions of `k`, every conjugacy class over `M` comes from `K`. -/
theorem mapScalars_surjective (ι : K →ₐ[k] M) :
    Function.Surjective (DiagonalizableHomClasses.mapScalars ι :
      DiagonalizableHomClasses k H (Multiplicative ℚ) K → DiagonalizableHomClasses k H _ M) := by
  intro c
  induction c with | h f
  -- A multiple `n f` is a cocharacter `l`, so `f` is `l` after the character of slope `1/n`.
  obtain ⟨n, hn, l, hl, -⟩ := exists_pos_existsUnique_character_one_comp_eq f
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : (character M (n : ℚ)⁻¹).comp l = f := scale_comp_injective M hn' <| by
    simpa [inv_mul_cancel₀ hn'] using hl
  -- Some conjugate `μ` of `l` has coefficients algebraic over `k`, hence in `K`.
  obtain ⟨μ, hμ, hint⟩ := CocharacterClass.exists_ofHom_eq_forall_isIntegral_coeff
    (GaloisPoints.cocharacterClassEquiv k M (.of k H) (Quotient.mk _ l))
  rw [← Equiv.symm_apply_eq, GaloisPoints.cocharacterClassEquiv_symm_ofHom] at hμ
  obtain ⟨g, hg⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hμ.symm
  have hcoeff (h : H) (x : Multiplicative ℚ) :
      (((character M (n : ℚ)⁻¹).comp (g • l)) (1 ⊗ₜ h)).coeff x ∈ Set.range ι := by
    rw [hg, BialgHom.comp_apply, ← AddMonoidAlgebra.sum_coeff_single (μ.hom (1 ⊗ₜ h)),
      Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum, sum_apply]
    refine sum_mem (S := ι.range) fun m _ ↦ ?_
    rw [character_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact (hint h m).mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) ι
    · exact zero_mem _
  obtain ⟨f₀, hf₀⟩ := (BialgHom.exists_mapScalars_eq_iff ι.injective).2 hcoeff
  exact ⟨.mk f₀, by
    rw [DiagonalizableHomClasses.mapScalars_mk, hf₀, character_comp_smul, hf,
      DiagonalizableHomClasses.mk_smul]⟩

/-- **The conjugacy classes of homomorphisms `D → G` over two algebraically closed extensions of `k`
correspond to each other**, for an embedding of one into the other. -/
theorem mapScalars_bijective (ι : K →ₐ[k] M) :
    Function.Bijective (DiagonalizableHomClasses.mapScalars ι :
      DiagonalizableHomClasses k H (Multiplicative ℚ) K → DiagonalizableHomClasses k H _ M) :=
  ⟨DiagonalizableHomClasses.mapScalars_injective ι, mapScalars_surjective ι⟩

end SlopeProtorus

/-! ### The Newton orbit space -/

section OrbitSpace

/-- **The Newton orbit space** `N(G)` of an affine group `G = Spec H` over a field `k`: the set of
the `G(k^{alg})`-conjugacy classes of homomorphisms `D → G` over the algebraic closure `k^{alg}`,
where `D` is the slope protorus, which are fixed by `Gal(k^{alg}/k)`. -/
abbrev NewtonOrbitSpace (k H : Type*) [Field k] [CommSemiring H] [HopfAlgebra k H] : Type _ :=
  MulAction.fixedPoints Gal(AlgebraicClosure k/k)
    (DiagonalizableHomClasses k H (Multiplicative ℚ) (AlgebraicClosure k))

namespace NewtonOrbitSpace

variable {k H H' H'' : Type*} [Field k] [CommSemiring H] [HopfAlgebra k H] [CommSemiring H']
  [HopfAlgebra k H'] [CommSemiring H''] [HopfAlgebra k H'']

/-- The map `N(G) → N(G')` of a homomorphism `G → G'` over `k`, given by its coordinate map `φ`. -/
noncomputable def map (φ : H' →ₐc[k] H) (c : NewtonOrbitSpace k H) : NewtonOrbitSpace k H' :=
  ⟨DiagonalizableHomClasses.map φ c.val, fun σ ↦ by
    rw [← DiagonalizableHomClasses.map_smul, c.property σ]⟩

/-- The conjugacy class underlying the image of `c` in `N(G')`. -/
@[simp]
theorem coe_map (φ : H' →ₐc[k] H) (c : NewtonOrbitSpace k H) :
    (map φ c).val = DiagonalizableHomClasses.map φ c.val :=
  (rfl)

/-- The identity of `G` induces the identity on `N(G)`. -/
@[simp]
theorem map_id (c : NewtonOrbitSpace k H) : map (.id k H) c = c :=
  Subtype.ext <| by rw [coe_map, DiagonalizableHomClasses.map_id]

/-- The map on Newton orbit spaces respects composition of homomorphisms. -/
@[simp]
theorem map_map (φ : H' →ₐc[k] H) (ψ : H'' →ₐc[k] H') (c : NewtonOrbitSpace k H) :
    map ψ (map φ c) = map (φ.comp ψ) c :=
  Subtype.ext <| by simp only [coe_map, DiagonalizableHomClasses.map_map]

/-- The element of `N(G)` given by a homomorphism `ν : D → G` over `k`. -/
noncomputable def ofHom (ν : H →ₐc[k] SlopeProtorus.CoordinateRing k) : NewtonOrbitSpace k H :=
  ⟨.mk (ν.monoidAlgebraBaseChange (AlgebraicClosure k)), fun σ ↦ by
    rw [DiagonalizableHomClasses.smul_mk, BialgHom.mapScalars_monoidAlgebraBaseChange]⟩

/-- The conjugacy class underlying the element given by `ν` is the class of the base change
of `ν`. -/
@[simp]
theorem coe_ofHom (ν : H →ₐc[k] SlopeProtorus.CoordinateRing k) :
    (ofHom ν).val = .mk (ν.monoidAlgebraBaseChange (AlgebraicClosure k)) :=
  (rfl)

/-- The image in `N(G')` of the element given by `ν : D → G` is given by the composite
`D → G → G'`. -/
@[simp]
theorem map_ofHom (φ : H' →ₐc[k] H) (ν : H →ₐc[k] SlopeProtorus.CoordinateRing k) :
    map φ (ofHom ν) = ofHom (ν.comp φ) :=
  Subtype.ext <| by
    rw [coe_map, coe_ofHom, coe_ofHom, DiagonalizableHomClasses.map_mk,
      BialgHom.monoidAlgebraBaseChange_comp]

/-- A homomorphism over `k` and a central one give the same element of `N(G)` exactly when they are
equal. -/
theorem ofHom_eq_ofHom_iff_of_isCentralPoint {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    {ν ν' : H →ₐc[k] SlopeProtorus.CoordinateRing k}
    (hν' : HopfAlgebra.IsCentralPoint (toConv ν'.toAlgHom)) : ofHom ν = ofHom ν' ↔ ν = ν' := by
  rw [← Subtype.val_inj, coe_ofHom, coe_ofHom,
    DiagonalizableHomClasses.mk_eq_mk_iff_of_isCentralPoint
      ((BialgHom.isCentralPoint_monoidAlgebraBaseChange_iff ν').2 hν')]
  exact (BialgHom.monoidAlgebraBaseChange_injective
    (algebraMap k (AlgebraicClosure k)).injective).eq_iff

end NewtonOrbitSpace

end OrbitSpace

end TauCeti
