/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.AlgebraicGeometry.TangentSpace.Affine
public import TauCeti.AlgebraicGeometry.TangentSpace.Map
public import TauCeti.RingTheory.Ideal.Cotangent.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import TauCeti.RingTheory.Ideal.Maps

/-!
# Differentials of functions at a rational point of an affine scheme

Let `A` be an algebra over a field `k`, and let `ρ : A →ₐ[k] k` be a `k`-rational point of
`Spec A`. The differential at `ρ` of a function `a : A` is the class of the germ of `a - ρ a` in
the Zariski cotangent space of `Spec A` at `ρ`. It is `k`-linear in `a`, satisfies the Leibniz
rule, and every cotangent vector is a differential. A tangent vector at `ρ` is therefore determined
by its values on the differentials of a family of generators of the `k`-algebra `A`: these values
are its coordinates in the affine space in which the generators embed `Spec A`.

The differential is the class of `a - ρ a` in `ker ρ ⧸ (ker ρ) ^ 2`, carried to the Zariski
cotangent space by `AlgHom.kernelCotangentLinearEquivZariski`. The linearity is for the `k`-algebra
structure on the stalk given by the structure morphism `Spec A ⟶ Spec k`, the one used for the
tangent maps of `TauCeti.AlgebraicGeometry.TangentSpace.Map`.

## Main declarations

* `AlgHom.kernelPointDifferential`: the differential at `ρ`, as a `k`-linear map from `A` to the
  Zariski cotangent space.
* `AlgHom.kernelPointDifferential_apply`: the differential of `a` as the class of a germ.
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

/-- The germ of `a` at the rational point `ρ` lies in the maximal ideal exactly when `ρ a = 0`. -/
theorem toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff {k A : Type u} [CommRing k] [IsDomain k]
    [CommRing A] [Algebra k A] (ρ : A →ₐ[k] k) (a : A) :
    StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint a ∈
      maximalIdeal ((Spec (.of A)).presheaf.stalk ρ.kernelPoint) ↔ ρ a = 0 := by
  rw [StructureSheaf.coe_toStalkAlgHom]
  refine (StructureSheaf.toStalk_mem_maximalIdeal_iff (R := .of A) ρ.kernelPoint a).trans ?_
  rw [kernelPoint_asIdeal]
  exact RingHom.mem_ker

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] (ρ : A →ₐ[k] k)

/-- The differential at the rational point `ρ` of `Spec A` of a function `a : A`: the class of the
germ of `a - ρ a` in the Zariski cotangent space. -/
def kernelPointDifferential :
    A →ₗ[k] ZariskiCotangentSpace (Spec (.of A)) ρ.kernelPoint :=
  ρ.kernelCotangentLinearEquivZariski.toLinearMap ∘ₗ ρ.kerCotangentMap

/-- The differential of `a` is the class of `a - ρ a` in `ker ρ ⧸ (ker ρ) ^ 2`, carried to the
Zariski cotangent space. -/
theorem kernelPointDifferential_eq_kernelCotangentLinearEquivZariski (a : A) :
    ρ.kernelPointDifferential a = ρ.kernelCotangentLinearEquivZariski (ρ.kerCotangentMap a) := by
  rw [kernelPointDifferential, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- The differential of a function vanishing at `ρ` is its class in `ker ρ ⧸ (ker ρ) ^ 2`, carried
to the Zariski cotangent space. -/
@[simp]
theorem kernelPointDifferential_coe (a : RingHom.ker (ρ : A →+* k)) :
    ρ.kernelPointDifferential a = ρ.kernelCotangentLinearEquivZariski (Ideal.toCotangent _ a) := by
  rw [kernelPointDifferential_eq_kernelCotangentLinearEquivZariski, kerCotangentMap_coe]

/-- The differential of `a` is the class of the germ of `a - ρ a`. -/
theorem kernelPointDifferential_apply (a : A) :
    ρ.kernelPointDifferential a = Ideal.toCotangent _
      ⟨StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint (a - algebraMap k A (ρ a)),
        (ρ.toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff _).mpr (by simp)⟩ := by
  rw [kernelPointDifferential_eq_kernelCotangentLinearEquivZariski, kerCotangentMap_apply,
    kernelCotangentLinearEquivZariski_toCotangent]
  refine congrArg _ (Subtype.ext ?_)
  simp only [ρ.coe_augmentationProjection]
  exact (StructureSheaf.algebraMap_stalk_Spec_apply (.of A) _ _).trans
    (congrFun (StructureSheaf.coe_toStalkAlgHom k (.of A) _) _).symm

/-- The differential of a constant function is zero. -/
@[simp]
theorem kernelPointDifferential_algebraMap (c : k) :
    ρ.kernelPointDifferential (algebraMap k A c) = 0 := by
  rw [kernelPointDifferential_eq_kernelCotangentLinearEquivZariski, kerCotangentMap_algebraMap,
    map_zero]

/-- The differential of the function `1` is zero. -/
@[simp]
theorem kernelPointDifferential_one : ρ.kernelPointDifferential 1 = 0 := by
  rw [kernelPointDifferential_eq_kernelCotangentLinearEquivZariski, kerCotangentMap_one, map_zero]

/-- The Leibniz rule for the differential at `ρ`. -/
theorem kernelPointDifferential_mul (a b : A) :
    ρ.kernelPointDifferential (a * b) =
      ρ a • ρ.kernelPointDifferential b + ρ b • ρ.kernelPointDifferential a := by
  simp only [kernelPointDifferential_eq_kernelCotangentLinearEquivZariski, kerCotangentMap_mul,
    map_add, map_smul]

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
    -- What is left differs from `hg` only in notation: `f.hom` is `ConcreteCategory.hom f`,
    -- `g.toRingHom x` is `g x`, and the stalks of `Spec A` are those of its structure presheaf. No
    -- lemma rewrites the last, because `toStalk` is stated for the structure presheaf.
    exact hg
  rw [kernelPointDifferential_apply, kernelPointDifferential_apply,
    Scheme.Hom.tangentMap_apply_toCotangent]
  exact congrArg (fun b ↦ v (Ideal.toCotangent _ b)) (Subtype.ext (hx.trans (by simp [x])))

/-- The differential of `a` at `ρ` vanishes exactly when `a - ρ a` lies in the square of the ideal
`ker ρ` of the point. -/
theorem kernelPointDifferential_eq_zero_iff (a : A) :
    ρ.kernelPointDifferential a = 0 ↔
      a - algebraMap k A (ρ a) ∈ RingHom.ker (ρ : A →+* k) ^ 2 := by
  rw [kernelPointDifferential_eq_kernelCotangentLinearEquivZariski, LinearEquiv.map_eq_zero_iff,
    kerCotangentMap_eq_zero_iff]

/-- The differential of `a` at `ρ` is nonzero if `a` has nonzero `ε`-part on some first-order curve
`ψ : A → k[ε]` through `ρ`. -/
theorem kernelPointDifferential_ne_zero_of_dualNumber {ρ : A →ₐ[k] k} (ψ : A →ₐ[k] DualNumber k)
    (hψ : ∀ a, (ψ a).fst = ρ a) {a : A} (hψa : (ψ a).snd ≠ 0) :
    ρ.kernelPointDifferential a ≠ 0 := by
  have hle : RingHom.ker (ρ : A →+* k) ≤
      (TrivSqZeroExt.kerIdeal k k).comap (ψ : A →+* DualNumber k) := fun b hb ↦ by
    rw [Ideal.mem_comap, TrivSqZeroExt.kerIdeal, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe,
      TrivSqZeroExt.fstHom_apply, hψ]
    exact RingHom.mem_ker.mp hb
  intro h
  have h2 := Ideal.map_mem_pow_of_le_comap _ hle ((ρ.kernelPointDifferential_eq_zero_iff a).mp h)
  rw [TrivSqZeroExt.kerIdeal_sq, Ideal.mem_bot] at h2
  exact hψa (by simpa [TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.snd h2)

/-- Every cotangent vector of `Spec A` at the rational point `ρ` is the differential of a
function. -/
theorem kernelPointDifferential_surjective : Function.Surjective ρ.kernelPointDifferential := by
  rw [kernelPointDifferential, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact ρ.kernelCotangentLinearEquivZariski.surjective.comp ρ.kerCotangentMap_surjective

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
