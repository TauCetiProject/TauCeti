/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
public import TauCeti.AlgebraicGeometry.TangentSpace.Map
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.Ideal.Cotangent.Localization

/-!
# Differentials of functions at a rational point of an affine scheme

Let `A` be an algebra over a field `k`, and let `ρ : A →ₐ[k] k` be a `k`-rational point of
`Spec A`. The differential at `ρ` of a function `a : A` is the class of the germ of `a - ρ a` in
the Zariski cotangent space of `Spec A` at `ρ`. It is `k`-linear in `a`, satisfies the Leibniz
rule, and every cotangent vector is a differential. A tangent vector at `ρ` is therefore determined
by its values on the differentials of a family of generators of the `k`-algebra `A`: these values
are its coordinates in the affine space in which the generators embed `Spec A`.

The linearity is for the `k`-algebra structure on the stalk given by the structure morphism
`Spec A ⟶ Spec k`, the one used for the tangent maps of
`TauCeti.AlgebraicGeometry.TangentSpace.Map`.
The comparison `AlgHom.kernelCotangentLinearEquivZariski` of
`TauCeti.AlgebraicGeometry.TangentSpace.Affine` is linear for the structure restricted from `A`,
which is equal to it but not by definition.

## Main declarations

* `AlgHom.kernelPointDifferential`: the differential at `ρ`, as a `k`-linear map from `A` to the
  Zariski cotangent space. It is defined over any domain `k`.
* `AlgHom.kernelPointDifferential_mul`: the Leibniz rule.
* `AlgHom.kernelPointDifferential_eq_zero_iff`: the functions with zero differential.
* `AlgHom.kernelPointDifferential_surjective`: every cotangent vector is a differential.
* `AlgHom.dual_ext_kernelPointDifferential`: a tangent vector is determined by its values on the
  differentials of algebra generators.
* `AlgHom.tangentMap_specMap_kernelPointDifferential`: the tangent map of `Spec g`, evaluated
  on differentials.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgHom

section Domain

variable {k A : Type u} [CommRing k] [IsDomain k] [CommRing A] [Algebra k A] (ρ : A →ₐ[k] k)

/-- The germ of `a` at the rational point `ρ` lies in the maximal ideal exactly when `ρ a = 0`. -/
theorem toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff (a : A) :
    StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint a ∈
      maximalIdeal ((Spec (.of A)).presheaf.stalk ρ.kernelPoint) ↔ ρ a = 0 := by
  rw [StructureSheaf.coe_toStalkAlgHom]
  refine (StructureSheaf.toStalk_mem_maximalIdeal_iff (R := .of A) ρ.kernelPoint a).trans ?_
  rw [kernelPoint_asIdeal]
  exact RingHom.mem_ker

/-- Taking germs identifies the cotangent space `ker ρ ⧸ (ker ρ) ^ 2` with the Zariski cotangent
space of `Spec A` at `ρ`. It is `k`-linear for the `k`-algebra structure that the stalk has because
`Spec A` lies over `Spec k`. -/
private def kerCotangentGerm : (RingHom.ker (ρ : A →+* k)).Cotangent →ₗ[k]
    ZariskiCotangentSpace (Spec (.of A)) ρ.kernelPoint :=
  Ideal.mapCotangent _ _ (StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint)
    fun a ha ↦ Ideal.mem_comap.mpr ((ρ.toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff a).mpr ha)

/-- The differential at the rational point `ρ` of `Spec A` of a function `a : A`: the class of the
germ of `a - ρ a` in the Zariski cotangent space. -/
def kernelPointDifferential :
    A →ₗ[k] ZariskiCotangentSpace (Spec (.of A)) ρ.kernelPoint :=
  ρ.kerCotangentGerm ∘ₗ ρ.kerCotangentMap

/-- The differential of `a` is the class of any element of the maximal ideal that is the germ of
`a - ρ a`. -/
theorem kernelPointDifferential_eq_toCotangent (a : A)
    {g : maximalIdeal ((Spec (.of A)).presheaf.stalk ρ.kernelPoint)}
    (hg : (g : (Spec (.of A)).presheaf.stalk ρ.kernelPoint) =
      StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint (a - algebraMap k A (ρ a))) :
    ρ.kernelPointDifferential a = Ideal.toCotangent _ g := by
  rw [kernelPointDifferential, LinearMap.comp_apply, kerCotangentMap_apply, kerCotangentGerm,
    Ideal.mapCotangent_toCotangent]
  exact congrArg _ (Subtype.ext ((congrArg _ (ρ.coe_augmentationProjection a)).trans hg.symm))

/-- The differential of a constant function is zero. -/
@[simp]
theorem kernelPointDifferential_algebraMap (c : k) :
    ρ.kernelPointDifferential (algebraMap k A c) = 0 := by
  rw [kernelPointDifferential, LinearMap.comp_apply, kerCotangentMap_algebraMap, map_zero]

/-- The Leibniz rule for the differential at `ρ`. -/
theorem kernelPointDifferential_mul (a b : A) :
    ρ.kernelPointDifferential (a * b) =
      ρ a • ρ.kernelPointDifferential b + ρ b • ρ.kernelPointDifferential a := by
  simp only [kernelPointDifferential, LinearMap.comp_apply, kerCotangentMap_mul, map_add, map_smul]

/-- **Tangent maps in coordinates.** For `g : A →ₐ[k] B` and a rational point `ρ` of `Spec B`, the
tangent map of `Spec g : Spec B ⟶ Spec A` at `ρ` takes a tangent vector `v` to the vector whose
value on the differential of `a : A` is the value of `v` on the differential of `g a`. -/
theorem tangentMap_specMap_kernelPointDifferential {B : Type u} [CommRing B] [Algebra k B]
    (g : A →ₐ[k] B) (ρ : B →ₐ[k] k)
    (h : Spec.map (CommRingCat.ofHom g.toRingHom) ρ.kernelPoint = (ρ.comp g).kernelPoint)
    (v : Module.Dual k (ZariskiCotangentSpace (Spec (.of B)) ρ.kernelPoint)) (a : A) :
    (Spec.map (CommRingCat.ofHom g.toRingHom)).tangentMap k h v
        ((ρ.comp g).kernelPointDifferential a) = v (ρ.kernelPointDifferential (g a)) := by
  let x := a - algebraMap k A (ρ (g a))
  have hx : (Spec.map (CommRingCat.ofHom g.toRingHom)).stalkAlgHom k h
      (StructureSheaf.toStalkAlgHom k (.of A) (ρ.comp g).kernelPoint x) =
        StructureSheaf.toStalkAlgHom k (.of B) ρ.kernelPoint (g x) := by
    have hg := congr($(StructureSheaf.stalkMap_toStalk_of_eq (CommRingCat.ofHom g.toRingHom)
      ρ.kernelPoint h.symm) x)
    rw [TopCat.Presheaf.stalkCongr_hom, CommRingCat.comp_apply, CommRingCat.comp_apply,
      CommRingCat.ofHom_apply] at hg
    rw [StructureSheaf.coe_toStalkAlgHom, StructureSheaf.coe_toStalkAlgHom, ← AlgHom.coe_toRingHom,
      Scheme.Hom.toRingHom_stalkAlgHom]
    exact hg
  rw [(ρ.comp g).kernelPointDifferential_eq_toCotangent a
      (g := ⟨_, ((ρ.comp g).toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff x).mpr
        (by simp [x])⟩) rfl, Scheme.Hom.tangentMap_apply_toCotangent]
  exact congrArg v (ρ.kernelPointDifferential_eq_toCotangent (g a)
    (hx.trans (by simp [x]))).symm

end Domain

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] (ρ : A →ₐ[k] k)

private theorem kerCotangentGerm_bijective : Function.Bijective ρ.kerCotangentGerm := by
  let p := RingHom.ker (ρ : A →+* k)
  have : p.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap k A c, ρ.commutes c⟩
  have : IsLocalization.AtPrime ((Spec (.of A)).presheaf.stalk ρ.kernelPoint) p := by
    have h := StructureSheaf.isLocalization_atPrime_stalk_Spec (.of A) ρ.kernelPoint
    simpa only [IsLocalization.AtPrime, kernelPoint_asIdeal] using h
  rw [show ⇑ρ.kerCotangentGerm =
    p.cotangentLocalizationEquiv ((Spec (.of A)).presheaf.stalk ρ.kernelPoint) from ?_]
  · exact LinearEquiv.bijective _
  · funext c
    obtain ⟨a, rfl⟩ := p.toCotangent_surjective c
    rw [kerCotangentGerm, Ideal.mapCotangent_toCotangent,
      Ideal.cotangentLocalizationEquiv_toCotangent]
    exact congrArg _ (Subtype.ext ((congrFun (StructureSheaf.coe_toStalkAlgHom k (.of A) _) _).trans
      (StructureSheaf.algebraMap_stalk_Spec_apply (.of A) _ _).symm))

/-- The differential of `a` at `ρ` vanishes exactly when `a - ρ a` lies in the square of the ideal
`ker ρ` of the point. -/
theorem kernelPointDifferential_eq_zero_iff (a : A) :
    ρ.kernelPointDifferential a = 0 ↔
      a - algebraMap k A (ρ a) ∈ RingHom.ker (ρ : A →+* k) ^ 2 := by
  rw [kernelPointDifferential, LinearMap.comp_apply, ← ρ.kerCotangentMap_eq_zero_iff]
  exact map_eq_zero_iff _ ρ.kerCotangentGerm_bijective.injective

/-- The differential at `ρ` of a function vanishing at `ρ` is nonzero if the function does not
vanish on some first-order curve `ψ : A → k[ε]` through `ρ`. -/
theorem kernelPointDifferential_ne_zero_of_dualNumber {ρ : A →ₐ[k] k} (ψ : A →ₐ[k] DualNumber k)
    (hψ : ∀ a, (ψ a).fst = ρ a) {a : A} (ha : ρ a = 0) (hψa : ψ a ≠ 0) :
    ρ.kernelPointDifferential a ≠ 0 := by
  rw [Ne, kernelPointDifferential_eq_zero_iff, ha, map_zero, sub_zero, pow_two]
  have hle : RingHom.ker (ρ : A →+* k) * RingHom.ker (ρ : A →+* k) ≤
      RingHom.ker (ψ : A →+* DualNumber k) := Ideal.mul_le.mpr fun b hb c hc ↦ by
    have hb' : (ψ b).fst = 0 := (hψ b).trans (RingHom.mem_ker.mp hb)
    have hc' : (ψ c).fst = 0 := (hψ c).trans (RingHom.mem_ker.mp hc)
    rw [RingHom.mem_ker, map_mul]
    ext <;> simp [hb', hc']
  exact fun h ↦ hψa (RingHom.mem_ker.mp (hle h))

/-- Every cotangent vector of `Spec A` at the rational point `ρ` is the differential of a
function. -/
theorem kernelPointDifferential_surjective : Function.Surjective ρ.kernelPointDifferential :=
  ρ.kerCotangentGerm_bijective.surjective.comp ρ.kerCotangentMap_surjective

/-- A tangent vector of `Spec A` at the rational point `ρ` is determined by its values on the
differentials of a set of generators of the `k`-algebra `A`. -/
theorem dual_ext_kernelPointDifferential {s : Set A} (hs : Algebra.adjoin k s = ⊤)
    {v w : Module.Dual k (ZariskiCotangentSpace (Spec (.of A)) ρ.kernelPoint)}
    (h : ∀ a ∈ s, v (ρ.kernelPointDifferential a) = w (ρ.kernelPointDifferential a)) : v = w := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨a, rfl⟩ := ρ.kernelPointDifferential_surjective c
  have ha : a ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap c => simp
  | add a b _ _ iha ihb => simp [iha, ihb]
  | mul a b _ _ iha ihb => simp [kernelPointDifferential_mul, iha, ihb]

end AlgHom
