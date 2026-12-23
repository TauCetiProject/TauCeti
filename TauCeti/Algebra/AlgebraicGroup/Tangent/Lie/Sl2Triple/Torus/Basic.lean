/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.WeylPoint
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import Mathlib.LinearAlgebra.Reflection
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.WeylPoint.Reflection
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.ConjugationWeight
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap

/-!
# The homomorphism from `SL₂` of a triple of root vectors

Let `G = Spec H` be an affine group of finite type over a field `k` of characteristic zero, and
let `t : IsSl2Triple h e f` be an `sl₂` triple in `Lie(G)`, with its homomorphism
`IsSl2Triple.sl2GroupSchemeHom : SL₂ → G`. Let `T` be a closed diagonalizable subgroup with
character group `X`, for instance a split maximal torus, such that `h` is tangent to `T` and `e` has
weight `α` under `T`. Then `f` has weight `-α`, and the following hold.

* The cocharacter `u ↦ diag(u, u⁻¹)` of the triple is a cocharacter `λ` of `T`. It satisfies
  `⟨α, λ⟩ = 2`, and `h` acts on the vectors of weight `χ` by the scalar `⟨χ, λ⟩`.
* The torus scales the root subgroups: `s · x(a) · s⁻¹ = x(α(s) a)` and
  `s · y(a) · s⁻¹ = y(α⁻¹(s) a)` for the images `x` and `y` of the upper and the lower unipotent
  subgroup of `SL₂`.
* The image `n` of the Weyl point `[[0, -1], [1, 0]]` of `SL₂` normalizes `T` and acts on the
  characters by the reflection `χ ↦ χ - ⟨χ, λ⟩ α`. If `T` is a split maximal torus, then `n`
  centralizes the kernel of `α`.

When `G` is reductive and `T` is a split maximal torus, `λ` is the coroot of `α`. Here the triple is
given, and `G` need not be reductive, smooth or connected.

For a general `T`, let `π : H → k[X]` be the coordinate morphism of `T`. The statements that involve
a cocharacter `ψ : X → ℤ` of `T`, namely those on the pairing, the weight of `f`, the root subgroup
of `f` and the reflection, have the hypothesis `π.cocharacter ψ = t.cocharacter`. By
`IsSl2Triple.existsUnique_cocharacter_eq`, there is a unique such `ψ` when `h` is tangent to `T`.
The scaling of the root subgroup of `e` needs only the weight of `e`.

## Main declarations

* `IsSl2Triple.existsUnique_cocharacter_eq` and
  `IsSl2Triple.existsUnique_splitMaximalTorus_cocharacter_eq`: the cocharacter of the triple factors
  uniquely through a closed diagonalizable subgroup whose Lie algebra contains `h`.
* `IsSl2Triple.pairing_eq_two` and `IsSl2Triple.lie_h_cotangentLinearEquiv`: `⟨α, λ⟩ = 2`, and `h`
  acts on vectors of weight `χ` by `⟨χ, λ⟩`.
* `IsSl2Triple.cotangentLinearEquiv_symm_f_mem_adjointWeightSpace_inv`: `f` has weight `-α`.
* `IsSl2Triple.mapDomain_mul_rootSubgroup_zero_one_mul_inv` and
  `IsSl2Triple.mapDomain_mul_rootSubgroup_one_zero_mul_inv`: `T` scales the root subgroups of `e`
  and `f` through `α` and `α⁻¹`.
* `IsSl2Triple.weylPoint`: the rational point `n` of `G`, natural in `G` by
  `IsSl2Triple.weylPoint_map`.
* `IsSl2Triple.normalizerCharacterHom_weylPoint` and
  `IsSl2Triple.normalizerCharacterHom_splitMaximalTorus_weylPoint`: `n` acts on the characters by a
  reflection.
* `IsSl2Triple.weylPoint_mem_centralizerKerNormalizerPoints`: `n` centralizes the kernel of `α`, for
  a split maximal torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11 and §21.b.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.1 and §8.1.
-/

public section

open CategoryTheory LieAlgebra TauCeti WithConv

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Derivation.adjointComodule

namespace IsSl2Triple

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

section Diagonalizable

variable {X : Type u} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {α : X}
  {ψ : X →* Multiplicative ℤ}

/-- **The cocharacter of an `sl₂` triple factors through a torus that contains `h`.** If `h` is
tangent to the closed diagonalizable subgroup `D(X)` of `G`, then the cocharacter of the triple is
the cocharacter of a unique homomorphism `ψ : X → ℤ`. -/
theorem existsUnique_cocharacter_eq (t : IsSl2Triple h e f) (hπ : Function.Surjective π)
    (hh : h ∈ (HopfIdeal.kerOfSurjective π hπ).lieSubalgebra (B := k)) :
    ∃! ψ : X →* Multiplicative ℤ, π.cocharacter ψ = t.cocharacter := by
  let I := HopfIdeal.kerOfSurjective π hπ
  -- The Lie algebra of the inverse image of `D(X)` in `𝔾ₘ` is everything, so `𝔾ₘ` maps into `D(X)`.
  have hI : I.map t.cocharacter = ⊥ := by
    apply HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_charZero
      (MultiplicativeGroup.geometricallyConnectedCommHopfAlgProperty_laurentPolynomial k)
    rw [eq_top_iff]
    rintro d -
    rw [HopfIdeal.lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply,
      t.derivationComp_cocharacter]
    exact (I.lieSubalgebra (B := k)).smul_mem _ hh
  have hker : I.toIdeal ≤ RingHom.ker t.cocharacter.toAlgHom.toRingHom := fun x hx ↦
    RingHom.mem_ker.mpr ((HopfIdeal.map_eq_bot_iff I t.cocharacter).mp hI hx)
  let F : MonoidAlgebra k X →ₐc[k] LaurentPolynomial k :=
    (Bialgebra.Quotient.liftBialgHom I.toIdeal t.cocharacter hker).comp
      (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toBialgHom
  have hF : F.comp π = t.cocharacter := BialgHom.ext fun x ↦ by
    rw [BialgHom.comp_apply, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
      HopfIdeal.kerLiftBialgEquiv_symm_apply, Bialgebra.Quotient.liftBialgHom_mk]
  let E := (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom
  refine ⟨MonoidAlgebra.mapDomainBialgHomPreimage k (E.comp F), ?_, fun ψ hψ ↦ ?_⟩
  · have h1 := π.toMultiplicativeBialgEquiv_comp_cocharacter
      (MonoidAlgebra.mapDomainBialgHomPreimage k (E.comp F))
    rw [MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage, BialgHom.comp_assoc, hF] at h1
    exact BialgHom.ext fun x ↦ (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).injective
      (DFunLike.congr_fun h1 x)
  · apply MonoidAlgebra.mapDomainBialgHom_injective k
    rw [MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage]
    refine BialgHom.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hπ y
    have h1 := DFunLike.congr_fun (π.toMultiplicativeBialgEquiv_comp_cocharacter ψ) x
    rw [hψ, ← hF] at h1
    exact h1.symm

/-- **`h` acts on vectors of weight `χ` by the scalar `⟨χ, ψ⟩`**, where `ψ` is the cocharacter of
the triple. -/
theorem lie_h_cotangentLinearEquiv (t : IsSl2Triple h e f) (hψ : π.cocharacter ψ = t.cocharacter)
    {χ : X} {x : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace π χ) :
    ⁅h, Derivation.cotangentLinearEquiv (B := k) x⁆ =
      (DiagonalizableGroup.pairing χ ψ : k) • Derivation.cotangentLinearEquiv (B := k) x := by
  rw [Derivation.adjointWeightSpace_eq_weightSpace] at hx
  have h1 := π.weightSpace_le_cocharacterWeightSpace_cocharacter
    (Module.Dual k (Bialgebra.CotangentSpace k H)) ψ χ hx
  rw [hψ, ← BialgHom.adjointWeightSpace_eq_cocharacterWeightSpace] at h1
  exact Module.End.mem_eigenspace_iff.mp
    ((t.map_cotangentLinearEquiv_adjointWeightSpace _).le (Submodule.mem_map_of_mem h1))

/-- **The weight of `e` pairs to two with the cocharacter of the triple**, because `[h, e] = 2e`. -/
theorem pairing_eq_two (t : IsSl2Triple h e f) (hψ : π.cocharacter ψ = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈ Derivation.adjointWeightSpace π α) :
    DiagonalizableGroup.pairing α ψ = 2 := by
  have h1 := t.lie_h_cotangentLinearEquiv hψ he
  rw [LinearEquiv.apply_symm_apply, t.lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul k] at h1
  have := smul_left_injective k t.e_ne_zero h1
  exact_mod_cast this.symm

/-- **If `h` is tangent to the torus and `e` has weight `α`, then `f` has weight `-α`.** The
hypothesis on `h` is that `ψ` is the cocharacter of the triple. -/
theorem cotangentLinearEquiv_symm_f_mem_adjointWeightSpace_inv (t : IsSl2Triple h e f)
    (hψ : π.cocharacter ψ = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈ Derivation.adjointWeightSpace π α) :
    (Derivation.cotangentLinearEquiv (B := k)).symm f ∈ Derivation.adjointWeightSpace π α⁻¹ := by
  classical
  let W := Derivation.adjointWeightSpace π
  let _ : DirectSum.Decomposition W :=
    (Derivation.isInternal_adjointWeightSpace π).chooseDecomposition
  let E := (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm
  have hEt : IsSl2Triple (E h) (E e) (E f) := t.mapLieEquiv E
  have hE (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
      E d = (Derivation.cotangentLinearEquiv (B := k)).symm d :=
    Derivation.cotangentDualLieEquiv_symm_apply d
  have hh1 : E h ∈ W 1 := by
    rw [hE, ← t.derivationComp_cocharacter_unit, ← hψ, ← π.cocharacter_id_comp ψ,
      derivationComp_comp]
    exact Derivation.cotangentLinearEquiv_symm_derivationComp_mem_adjointWeightSpace_one π _
  have heW : E e ∈ W α := by rwa [hE]
  -- The component `f₀` of `f` of weight `α⁻¹` also completes `h` and `e` to a triple, so it is `f`.
  set f₀ : Module.Dual k (Bialgebra.CotangentSpace k H) :=
    (DirectSum.decompose W (E f) α⁻¹).val
  have hef : ⁅E e, f₀⁆ = E h := by
    have h1 := DirectSum.map_decompose_shift W W (ad k _ (E e)).toAddMonoidHom (α * ·)
      (mul_right_injective α) (fun i x hx ↦ Derivation.lie_mem_adjointWeightSpace_mul heW hx)
      α⁻¹ (E f)
    simp only [LinearMap.toAddMonoidHom_coe, ad_apply] at h1
    have hh1' : E h ∈ W (α * α⁻¹) := by rwa [mul_inv_cancel]
    rwa [hEt.lie_e_f, DirectSum.decompose_of_mem_same W hh1'] at h1
  have hhf : ⁅E h, f₀⁆ = -(2 • f₀) := by
    have h1 := DirectSum.map_decompose_shift W W (ad k _ (E h)).toAddMonoidHom id
      Function.injective_id (fun i x hx ↦ by
        have h2 := Derivation.lie_mem_adjointWeightSpace_mul hh1 hx
        rwa [one_mul] at h2) α⁻¹ (E f)
    simp only [LinearMap.toAddMonoidHom_coe, ad_apply, id_eq] at h1
    rw [h1, hEt.lie_h_f_nsmul, ← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k, ← neg_smul,
      ← neg_smul, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
  have ht₀ : IsSl2Triple (E h) (E e) f₀ := ⟨hEt.h_ne_zero, hef, hEt.lie_h_e_nsmul, hhf⟩
  rw [← hE, hEt.f_eq_of_isSl2Triple k ht₀]
  exact (DirectSum.decompose W (E f) α⁻¹).property

variable (π α) in
/-- The group `D(X)` normalizes the image in `G` of the upper root subgroup of `SL₂` through the
character `α` exactly when `e` has weight `α`. -/
theorem hasConjugationWeight_rootSubgroup_zero_one_iff (t : IsSl2Triple h e f) :
    (t.sl2CoordinateMap ≫ SpecialLinear.rootSubgroupCoordinateMap (R := k)
        (zero_ne_one : (0 : Fin 2) ≠ 1)).hom.HasConjugationWeight π α ↔
      (Derivation.cotangentLinearEquiv (B := k)).symm e ∈ Derivation.adjointWeightSpace π α := by
  rw [BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace,
    t.derivationComp_sl2CoordinateMap_rootSubgroup_zero_one]

variable (π α) in
/-- The group `D(X)` normalizes the image in `G` of the lower root subgroup of `SL₂` through the
character `α` exactly when `f` has weight `α`. -/
theorem hasConjugationWeight_rootSubgroup_one_zero_iff (t : IsSl2Triple h e f) :
    (t.sl2CoordinateMap ≫ SpecialLinear.rootSubgroupCoordinateMap (R := k)
        (one_ne_zero : (1 : Fin 2) ≠ 0)).hom.HasConjugationWeight π α ↔
      (Derivation.cotangentLinearEquiv (B := k)).symm f ∈ Derivation.adjointWeightSpace π α := by
  rw [BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace,
    t.derivationComp_sl2CoordinateMap_rootSubgroup_one_zero]

/-- **The torus scales the root subgroup of `e` through its weight.** Let `x : 𝔾ₐ → G` be the
composite of the homomorphism `SL₂ → G` of the triple with the upper root subgroup, whose
differential sends `1` to `e`. If `e` has weight `α`, then `s · x(a) · s⁻¹ = x(α(s) a)` for all
points `s` of `D(X)` and `a` of `𝔾ₐ` with values in a commutative algebra. -/
theorem mapDomain_mul_rootSubgroup_zero_one_mul_inv (t : IsSl2Triple h e f)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈ Derivation.adjointWeightSpace π α)
    {A : Type*} [CommRing A] [Algebra k A] (s : WithConv (MonoidAlgebra k X →ₐ[k] A)) (a : A) :
    π.mapDomain s *
          (t.sl2CoordinateMap ≫ SpecialLinear.rootSubgroupCoordinateMap (R := k)
            (zero_ne_one : (0 : Fin 2) ≠ 1)).hom.mapDomain
              (AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd a)) *
        (π.mapDomain s)⁻¹ =
      (t.sl2CoordinateMap ≫ SpecialLinear.rootSubgroupCoordinateMap (R := k)
        (zero_ne_one : (0 : Fin 2) ≠ 1)).hom.mapDomain (AdditiveGroup.gaPointsMulEquiv.symm
          (Multiplicative.ofAdd (s.ofConv (MonoidAlgebra.single α 1) * a))) :=
  mul_inv_eq_of_eq_mul
    (((t.hasConjugationWeight_rootSubgroup_zero_one_iff π α).mpr he).mapDomain_mul_mapDomain s a)

/-- **The torus scales the root subgroup of `f` through the inverse of the weight of `e`.** Let
`y : 𝔾ₐ → G` be the composite of the homomorphism `SL₂ → G` of the triple with the lower root
subgroup, whose differential sends `1` to `f`. If `ψ` is the cocharacter of the triple and `e` has
weight `α`, then `s · y(a) · s⁻¹ = y(α⁻¹(s) a)` for all points `s` of `D(X)` and `a` of `𝔾ₐ` with
values in a commutative algebra. -/
theorem mapDomain_mul_rootSubgroup_one_zero_mul_inv (t : IsSl2Triple h e f)
    (hψ : π.cocharacter ψ = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈ Derivation.adjointWeightSpace π α)
    {A : Type*} [CommRing A] [Algebra k A] (s : WithConv (MonoidAlgebra k X →ₐ[k] A)) (a : A) :
    π.mapDomain s *
          (t.sl2CoordinateMap ≫ SpecialLinear.rootSubgroupCoordinateMap (R := k)
            (one_ne_zero : (1 : Fin 2) ≠ 0)).hom.mapDomain
              (AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd a)) *
        (π.mapDomain s)⁻¹ =
      (t.sl2CoordinateMap ≫ SpecialLinear.rootSubgroupCoordinateMap (R := k)
        (one_ne_zero : (1 : Fin 2) ≠ 0)).hom.mapDomain (AdditiveGroup.gaPointsMulEquiv.symm
          (Multiplicative.ofAdd (s.ofConv (MonoidAlgebra.single α⁻¹ 1) * a))) :=
  mul_inv_eq_of_eq_mul
    (((t.hasConjugationWeight_rootSubgroup_one_zero_iff π α⁻¹).mpr
      (t.cotangentLinearEquiv_symm_f_mem_adjointWeightSpace_inv hψ he)).mapDomain_mul_mapDomain s a)

end Diagonalizable

/-- **The Weyl point of an `sl₂` triple**: the rational point of `G` that is the image of the Weyl
point `[[0, -1], [1, 0]]` of `SL₂` under the homomorphism `SL₂ → G` of the triple. -/
noncomputable def weylPoint (t : IsSl2Triple h e f) : WithConv (H →ₐ[k] k) :=
  t.sl2CoordinateMap.hom.mapDomain (SpecialLinear.weylPoint k)

/-- The Weyl point of a triple is the image of the Weyl point of `SL₂`. The corresponding morphism
of group schemes is described by `groupSchemePointMulEquiv_comp_sl2GroupSchemeHom`. -/
theorem weylPoint_def (t : IsSl2Triple h e f) :
    t.weylPoint = t.sl2CoordinateMap.hom.mapDomain (SpecialLinear.weylPoint k) := (rfl)

/-- **Naturality of the Weyl point** along a morphism of finite-type affine groups. -/
theorem weylPoint_map {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    (t : IsSl2Triple h e f) (φ : CommHopfAlgCat.of k H' ⟶ CommHopfAlgCat.of k H)
    (hφ : derivationCompLieHom (B := k) φ.hom h ≠ 0) :
    (t.map (derivationCompLieHom (B := k) φ.hom) hφ).weylPoint = φ.hom.mapDomain t.weylPoint := by
  rw [weylPoint_def, t.sl2CoordinateMap_map φ hφ, CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, ← weylPoint_def]

section Diagonalizable

variable {X : Type u} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {α : X}
  {ψ : X →* Multiplicative ℤ}

/-- The reflection `χ ↦ χ / α ^ ⟨χ, ψ⟩` of the character group, for `⟨α, ψ⟩ = 2`. -/
private theorem exists_mulAut_reflection (hα : DiagonalizableGroup.pairing α ψ = 2) :
    ∃ w : MulAut X, w.symm = w ∧ ∀ χ, w χ = χ / α ^ DiagonalizableGroup.pairing χ ψ := by
  have h : (MonoidHom.toAdditiveLeft ψ).toIntLinearMap (Additive.ofMul α) = 2 := by
    simpa [DiagonalizableGroup.pairing_def] using hα
  refine ⟨MulEquiv.toAdditive.symm (Module.reflection h).toAddEquiv, ?_, fun χ ↦ ?_⟩
  · ext χ
    simp
  · simp [Module.reflection_apply, DiagonalizableGroup.pairing_def]

/-- Conjugation by the Weyl point restricts to the torus as the reflection. -/
private theorem comp_pointConjugationAlgHom_weylPoint
    (t : IsSl2Triple h e f) (hψ : π.cocharacter ψ = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈ Derivation.adjointWeightSpace π α)
    {w : MulAut X} (hw : ∀ χ, w χ = χ / α ^ DiagonalizableGroup.pairing χ ψ) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom t.weylPoint) =
      (MonoidAlgebra.domCongr k k w).toAlgHom.comp π.toAlgHom := by
  rw [t.weylPoint_def]
  exact SpecialLinear.comp_pointConjugationAlgHom_mapDomain_weylPoint
    ((t.hasConjugationWeight_rootSubgroup_zero_one_iff π α).mpr he)
    ((t.hasConjugationWeight_rootSubgroup_one_zero_iff π α⁻¹).mpr
      (t.cotangentLinearEquiv_symm_f_mem_adjointWeightSpace_inv hψ he))
    (hψ.trans t.cocharacter_def) w fun χ ↦ by rw [hw, DiagonalizableGroup.pairing_def]

/-- Conjugation by the inverse of the Weyl point restricts to the torus as the same reflection. -/
private theorem comp_pointConjugationAlgHom_inv_weylPoint
    (t : IsSl2Triple h e f) (hψ : π.cocharacter ψ = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈ Derivation.adjointWeightSpace π α)
    {w : MulAut X} (hsymm : w.symm = w)
    (hw : ∀ χ, w χ = χ / α ^ DiagonalizableGroup.pairing χ ψ) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom t.weylPoint⁻¹) =
      (MonoidAlgebra.domCongr k k w).toAlgHom.comp π.toAlgHom := by
  have h1 := HopfAlgebra.comp_pointConjugationAlgHom_eq_symm_comp π.toAlgHom t.weylPoint⁻¹
    (MonoidAlgebra.domCongr k k w)
    (by rw [inv_inv]; exact t.comp_pointConjugationAlgHom_weylPoint hψ he hw)
  rwa [MonoidAlgebra.domCongr_symm, hsymm] at h1

/-- **The Weyl point of a triple normalizes the torus**, if `h` is tangent to the torus and `e` is a
weight vector. -/
theorem weylPoint_mem_normalizerPoints (t : IsSl2Triple h e f) (hπ : Function.Surjective π)
    (hψ : π.cocharacter ψ = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈
      Derivation.adjointWeightSpace π α) : t.weylPoint ∈ π.normalizerPoints hπ := by
  obtain ⟨w, hsymm, hw⟩ := exists_mulAut_reflection (t.pairing_eq_two hψ he)
  exact π.mem_normalizerPoints_of_comp_eq hπ _ w
    (t.comp_pointConjugationAlgHom_inv_weylPoint hψ he hsymm hw)

/-- **The Weyl point of a triple acts on the characters of the torus by the reflection**
`χ ↦ χ / α ^ ⟨χ, ψ⟩`, where `α` is the weight of `e` and `ψ` is the cocharacter of the triple. -/
theorem normalizerCharacterHom_weylPoint (t : IsSl2Triple h e f) (hπ : Function.Surjective π)
    (hψ : π.cocharacter ψ = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈ Derivation.adjointWeightSpace π α)
    (χ : X) :
    π.normalizerCharacterHom hπ ⟨t.weylPoint, t.weylPoint_mem_normalizerPoints hπ hψ he⟩ χ =
      χ / α ^ DiagonalizableGroup.pairing χ ψ := by
  obtain ⟨w, hsymm, hw⟩ := exists_mulAut_reflection (t.pairing_eq_two hψ he)
  rw [π.normalizerCharacterHom_of_comp_eq hπ _ w
    (t.comp_pointConjugationAlgHom_inv_weylPoint hψ he hsymm hw), hw]

/-- Conjugation by the Weyl point is trivial on the kernel of the weight of `e`. -/
private theorem comp_pointConjugationAlgHom_weylPoint_of_ker (t : IsSl2Triple h e f)
    (hψ : π.cocharacter ψ = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈ Derivation.adjointWeightSpace π α) :
    ((MonoidAlgebra.mapDomainBialgHom k (QuotientGroup.mk' (Subgroup.zpowers α))).comp
        π).toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom t.weylPoint) =
      ((MonoidAlgebra.mapDomainBialgHom k (QuotientGroup.mk' (Subgroup.zpowers α))).comp
        π).toAlgHom := by
  obtain ⟨w, -, hw⟩ := exists_mulAut_reflection (t.pairing_eq_two hψ he)
  have hq : (MonoidAlgebra.mapDomainBialgHom k
      (QuotientGroup.mk' (Subgroup.zpowers α))).toAlgHom.comp
        (MonoidAlgebra.domCongr k k w).toAlgHom =
      (MonoidAlgebra.mapDomainBialgHom k (QuotientGroup.mk' (Subgroup.zpowers α))).toAlgHom := by
    apply MonoidAlgebra.algHom_ext (R := k) (A := k) (M := X) (fun χ ↦ ?_) (by ext)
    have h1 : ((w χ : X) : X ⧸ Subgroup.zpowers α) = χ := by
      rw [hw, QuotientGroup.mk_div, QuotientGroup.mk_zpow, (QuotientGroup.eq_one_iff α).mpr
        (Subgroup.mem_zpowers α), one_zpow, div_one]
    simp [h1]
  rw [BialgHom.comp_toAlgHom, AlgHom.comp_assoc,
    t.comp_pointConjugationAlgHom_weylPoint hψ he hw, ← AlgHom.comp_assoc, hq]

end Diagonalizable

section SplitMaximalTorus

variable {r : ℕ} {T : SplitMaximalTorus k (CommHopfAlgCat.of k H) r}
  {α : ULift.{u} (Fin r) →₀ ℤ} {c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ}

/-- The reflection of a character in multiplicative and in additive notation. -/
private theorem ofAdd_div_zpow_pairing {M : Type*} [AddCommGroup M] (α χ : M) (c : M →+ ℤ) :
    Multiplicative.ofAdd χ / Multiplicative.ofAdd α ^
        DiagonalizableGroup.pairing (Multiplicative.ofAdd χ) c.toMultiplicative =
      Multiplicative.ofAdd (χ - c χ • α) := by
  rw [DiagonalizableGroup.pairing_def, ofAdd_sub, ofAdd_zsmul]
  simp

/-- **The cocharacter of an `sl₂` triple whose `h` is tangent to a split maximal torus** is the
cocharacter of a unique additive map from the character lattice to `ℤ`. -/
theorem existsUnique_splitMaximalTorus_cocharacter_eq (t : IsSl2Triple h e f)
    (T : SplitMaximalTorus k (CommHopfAlgCat.of k H) r)
    (hh : h ∈ T.definingIdeal.lieSubalgebra (B := k)) :
    ∃! c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ,
      T.coordinateMap.hom.cocharacter c.toMultiplicative = t.cocharacter := by
  have hI : T.definingIdeal = HopfIdeal.kerOfSurjective T.coordinateMap.hom T.surjective :=
    HopfIdeal.ext fun x ↦ by rw [T.mem_definingIdeal, HopfIdeal.mem_kerOfSurjective]
  rw [hI] at hh
  obtain ⟨ψ, hψ, huniq⟩ := t.existsUnique_cocharacter_eq T.surjective hh
  exact ⟨AddMonoidHom.toMultiplicative.symm ψ, hψ, fun c hc ↦
    AddMonoidHom.toMultiplicative.eq_symm_apply.mpr (huniq _ hc)⟩

/-- **`h` acts on the vectors of weight `χ` of a split maximal torus by the scalar `c χ`**, where
`c` is the cocharacter of the triple. -/
theorem lie_h_splitMaximalTorus (t : IsSl2Triple h e f)
    (hc : T.coordinateMap.hom.cocharacter c.toMultiplicative = t.cocharacter)
    {χ : ULift.{u} (Fin r) →₀ ℤ} {x : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ)) :
    ⁅h, Derivation.cotangentLinearEquiv (B := k) x⁆ =
      (c χ : k) • Derivation.cotangentLinearEquiv (B := k) x :=
  (t.lie_h_cotangentLinearEquiv hc hx).trans <| congrArg
    (fun n : ℤ ↦ (n : k) • Derivation.cotangentLinearEquiv (B := k) x)
      (DiagonalizableGroup.pairing_def (Multiplicative.ofAdd χ) c.toMultiplicative)

/-- **The coroot of a triple takes the value two on the weight of `e`.** -/
theorem splitMaximalTorus_pairing_eq_two (t : IsSl2Triple h e f)
    (hc : T.coordinateMap.hom.cocharacter c.toMultiplicative = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)) : c α = 2 :=
  (DiagonalizableGroup.pairing_def (Multiplicative.ofAdd α) c.toMultiplicative).symm.trans
    (t.pairing_eq_two hc he)

/-- **The Weyl point of a triple acts on the characters of a split maximal torus by the reflection**
`χ ↦ χ - c χ • α`, where `α` is the weight of `e` and `c` is the cocharacter of the triple. -/
theorem normalizerCharacterHom_splitMaximalTorus_weylPoint (t : IsSl2Triple h e f)
    (hc : T.coordinateMap.hom.cocharacter c.toMultiplicative = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective
        ⟨t.weylPoint, t.weylPoint_mem_normalizerPoints T.surjective hc he⟩
          (Multiplicative.ofAdd χ) =
      Multiplicative.ofAdd (χ - c χ • α) :=
  (t.normalizerCharacterHom_weylPoint T.surjective hc he _).trans
    (ofAdd_div_zpow_pairing α χ c)

/-- **The Weyl point of a triple centralizes the kernel of the weight of `e`**, as a normalizer
point of a split maximal torus. -/
theorem weylPoint_mem_centralizerKerNormalizerPoints (t : IsSl2Triple h e f)
    (hc : T.coordinateMap.hom.cocharacter c.toMultiplicative = t.cocharacter)
    (he : (Derivation.cotangentLinearEquiv (B := k)).symm e ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)) :
    ⟨t.weylPoint, t.weylPoint_mem_normalizerPoints T.surjective hc he⟩ ∈
      T.centralizerKerNormalizerPoints α := by
  rw [T.mem_centralizerKerNormalizerPoints_iff, T.kerCoordinateMap_def]
  exact t.comp_pointConjugationAlgHom_weylPoint_of_ker hc he

end SplitMaximalTorus

end IsSl2Triple
