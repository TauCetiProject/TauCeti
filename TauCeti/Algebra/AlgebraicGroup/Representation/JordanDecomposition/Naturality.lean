/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import TauCeti.Algebra.Group.Hom.Powers

/-!
# Naturality of Jordan decomposition for algebraic-group points

A bialgebra morphism `φ : H₁ →ₐc[k] H₂` between coordinate Hopf algebras represents a
homomorphism in the opposite direction between the corresponding affine groups. On points this
homomorphism is precomposition, `BialgHom.mapDomain φ`.

This file proves that point-level Jordan decomposition is natural under these homomorphisms. The
key compatibility is representation-theoretic: acting by the precomposed point on an
`H₁`-comodule is the same as first corestricting that comodule along `φ` and then acting by the
original `H₂`-point. The earlier point-action and semisimple-point APIs provide this compatibility;
uniqueness of the commuting semisimple--unipotent factorization then identifies the images of both
Jordan factors.

## Main declarations

* `TauCeti.HopfAlgebra.Point.jordanDecomposition_mapDomain`: Jordan decomposition commutes with
  a homomorphism of affine groups.
* `TauCeti.HopfAlgebra.Point.semisimplePart_mapDomain` and
  `TauCeti.HopfAlgebra.Point.unipotentPart_mapDomain`: the two component formulas, with
  `semisimplePart_toConv_comp` and `unipotentPart_toConv_comp` as their simp-normal forms.
* `TauCeti.HopfAlgebra.Point.exists_isConj_semisimplePart_pow`: conjugacy of semisimple parts lifts
  through a homomorphism with finite kernel, up to a nonzero power.
* `TauCeti.HopfAlgebra.isSemisimplePoint_mapDomain_iff_of_surjective`: precomposition by a
  surjective coordinate morphism detects semisimple points.
* `TauCeti.HopfAlgebra.isSemisimplePoint_semisimplePart`: the semisimple part of a point is a
  semisimple point.
* `TauCeti.HopfAlgebra.isSemisimplePoint_iff_semisimplePart_eq_self`: a point is semisimple exactly
  when it equals its semisimple part.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

universe u

namespace HopfAlgebra

variable {k H₁ H₂ K : Type u}
variable [Field k] [CommRing H₁] [CommRing H₂]
variable [_root_.HopfAlgebra k H₁] [_root_.HopfAlgebra k H₂]
variable [Field K] [Algebra k K]

/-- The semisimple part of a point is a semisimple point. -/
@[simp]
theorem isSemisimplePoint_semisimplePart [PerfectField K] (g : WithConv (H₁ →ₐ[k] K)) :
    IsSemisimplePoint (Point.semisimplePart k H₁ K g) :=
  (isSemisimplePoint_def _).2 (Point.isSemisimple_pointsAction_semisimplePart k H₁ K g)

namespace Point

variable [PerfectField K]

/-- The Jordan decomposition of an algebraic-group point commutes with a homomorphism of affine
groups. The coordinate-algebra morphism points in the opposite direction. -/
theorem jordanDecomposition_mapDomain (φ : H₁ →ₐc[k] H₂)
    (g : WithConv (H₂ →ₐ[k] K)) :
    jordanDecomposition k H₁ K (BialgHom.mapDomain φ g) =
      (BialgHom.mapDomain φ (semisimplePart k H₂ K g),
        BialgHom.mapDomain φ (unipotentPart k H₂ K g)) := by
  symm
  apply (eq_jordanDecomposition_iff k H₁ K (BialgHom.mapDomain φ g) _ _).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isSemisimplePoint_def _).1 ((isSemisimplePoint_semisimplePart g).mapDomain φ)
  · rw [isUnipotentPoint_def]
    intro M
    rw [← Comodule.pointsAction_corestrict_obj φ M]
    exact isUnipotent_pointsAction_unipotentPart k H₂ K g
      ((FGComoduleCat.corestrict φ.toCoalgHom).obj M)
  · exact (commute_semisimplePart_unipotentPart k H₂ K g).map (BialgHom.mapDomain φ)
  · rw [← map_mul, semisimplePart_mul_unipotentPart]

/-- Simp-normal form of `jordanDecomposition_mapDomain`, with each precomposed point written
after normalization by `BialgHom.mapDomain_apply`. -/
@[simp]
theorem jordanDecomposition_toConv_comp (φ : H₁ →ₐc[k] H₂)
    (g : WithConv (H₂ →ₐ[k] K)) :
    jordanDecomposition k H₁ K (toConv (g.ofConv.comp (φ : H₁ →ₐ[k] H₂))) =
      (toConv ((semisimplePart k H₂ K g).ofConv.comp (φ : H₁ →ₐ[k] H₂)),
        toConv ((unipotentPart k H₂ K g).ofConv.comp (φ : H₁ →ₐ[k] H₂))) := by
  simpa only [BialgHom.mapDomain_apply] using jordanDecomposition_mapDomain φ g

/-- Taking the semisimple part commutes with precomposition by a bialgebra morphism, the
contravariant coordinate-algebra form of an affine-group homomorphism. -/
theorem semisimplePart_mapDomain (φ : H₁ →ₐc[k] H₂)
    (g : WithConv (H₂ →ₐ[k] K)) :
    semisimplePart k H₁ K (BialgHom.mapDomain φ g) =
      BialgHom.mapDomain φ (semisimplePart k H₂ K g) := by
  simpa only [jordanDecomposition_fst] using
      congrArg Prod.fst (jordanDecomposition_mapDomain φ g)

/-- Taking the unipotent part commutes with precomposition by a bialgebra morphism, the
contravariant coordinate-algebra form of an affine-group homomorphism. -/
theorem unipotentPart_mapDomain (φ : H₁ →ₐc[k] H₂)
    (g : WithConv (H₂ →ₐ[k] K)) :
    unipotentPart k H₁ K (BialgHom.mapDomain φ g) =
      BialgHom.mapDomain φ (unipotentPart k H₂ K g) := by
  simpa only [jordanDecomposition_snd] using
      congrArg Prod.snd (jordanDecomposition_mapDomain φ g)

/-- Simp-normal form of `semisimplePart_mapDomain`: taking the semisimple part commutes
with `BialgHom.mapDomain φ`, written after normalization by `BialgHom.mapDomain_apply`. -/
@[simp]
theorem semisimplePart_toConv_comp (φ : H₁ →ₐc[k] H₂)
    (g : WithConv (H₂ →ₐ[k] K)) :
    semisimplePart k H₁ K (toConv (g.ofConv.comp (φ : H₁ →ₐ[k] H₂))) =
      toConv ((semisimplePart k H₂ K g).ofConv.comp (φ : H₁ →ₐ[k] H₂)) := by
  simpa only [BialgHom.mapDomain_apply] using semisimplePart_mapDomain φ g

/-- Simp-normal form of `unipotentPart_mapDomain`: taking the unipotent part commutes
with `BialgHom.mapDomain φ`, written after normalization by `BialgHom.mapDomain_apply`. -/
@[simp]
theorem unipotentPart_toConv_comp (φ : H₁ →ₐc[k] H₂)
    (g : WithConv (H₂ →ₐ[k] K)) :
    unipotentPart k H₁ K (toConv (g.ofConv.comp (φ : H₁ →ₐ[k] H₂))) =
      toConv ((unipotentPart k H₂ K g).ofConv.comp (φ : H₁ →ₐ[k] H₂)) := by
  simpa only [BialgHom.mapDomain_apply] using unipotentPart_mapDomain φ g

/-- **Conjugacy of semisimple parts along a homomorphism with finite kernel.** Let `G₂ → G₁` be
surjective with finite kernel on points. If the images in `G₁` of two points `g` and `g'` of `G₂`
have conjugate semisimple parts, then so do `g` and `g'`, up to a common nonzero power. -/
theorem exists_isConj_semisimplePart_pow {φ : H₁ →ₐc[k] H₂}
    [Finite (BialgHom.mapDomain (A := K) φ).ker]
    (hφ : Function.Surjective (BialgHom.mapDomain (A := K) φ)) {g g' : WithConv (H₂ →ₐ[k] K)}
    (h : IsConj (semisimplePart k H₁ K (BialgHom.mapDomain φ g))
      (semisimplePart k H₁ K (BialgHom.mapDomain φ g'))) :
    ∃ n : ℕ, n ≠ 0 ∧ IsConj (semisimplePart k H₂ K g ^ n) (semisimplePart k H₂ K g' ^ n) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨c, rfl⟩ := hφ c
  rw [semisimplePart_mapDomain, semisimplePart_mapDomain, ← map_inv, ← map_mul, ← map_mul] at hc
  obtain ⟨n, hn, hpow⟩ := MonoidHom.exists_pow_eq_pow_of_finite_image_ker (.id _)
    (BialgHom.mapDomain (A := K) φ) (Set.toFinite _) hc
  exact ⟨n, hn, isConj_iff.2 ⟨c, by simpa only [MonoidHom.id_apply, conj_pow] using hpow⟩⟩

end Point

variable [PerfectField K]

/-- A point is semisimple exactly when its unipotent part is the identity. -/
theorem isSemisimplePoint_iff_unipotentPart_eq_one (g : WithConv (H₁ →ₐ[k] K)) :
    IsSemisimplePoint g ↔ Point.unipotentPart k H₁ K g = 1 := by
  constructor
  · intro hg
    exact Point.unipotentPart_eq_one_of_isSemisimple k H₁ K
      ((isSemisimplePoint_def g).mp hg)
  · intro hu
    rw [isSemisimplePoint_def]
    intro M
    have hdecomp := Point.jordanDecomposition_spec k H₁ K g
    have hg_eq : g = (Point.jordanDecomposition k H₁ K g).1 := by
      have hmul := hdecomp.2.2.2
      rw [Point.jordanDecomposition_snd, hu, mul_one] at hmul
      exact hmul
    rw [hg_eq]
    exact hdecomp.1 M

/-- A point is semisimple exactly when it equals its semisimple part. -/
theorem isSemisimplePoint_iff_semisimplePart_eq_self (g : WithConv (H₁ →ₐ[k] K)) :
    IsSemisimplePoint g ↔ Point.semisimplePart k H₁ K g = g :=
  ⟨fun hg ↦ Point.semisimplePart_eq_self k H₁ K ((isSemisimplePoint_def g).mp hg),
    fun hg ↦ hg ▸ isSemisimplePoint_semisimplePart g⟩

/-- Precomposition with a surjective coordinate Hopf-algebra morphism detects semisimple points.

Contravariantly, this says that a point of a closed subgroup is semisimple exactly when its image
in the ambient affine group is semisimple. -/
@[simp]
theorem isSemisimplePoint_mapDomain_iff_of_surjective
    (f : H₁ →ₐc[k] H₂) (hf : Function.Surjective f)
    (g : WithConv (H₂ →ₐ[k] K)) :
    IsSemisimplePoint (toConv (g.ofConv.comp (f : H₁ →ₐ[k] H₂))) ↔ IsSemisimplePoint g := by
  constructor
  · intro hg
    rw [isSemisimplePoint_iff_unipotentPart_eq_one] at hg ⊢
    rw [Point.unipotentPart_toConv_comp, ← BialgHom.mapDomain_apply] at hg
    let f' : CommHopfAlgCat.of k H₁ ⟶ CommHopfAlgCat.of k H₂ := CommHopfAlgCat.ofHom f
    apply CommHopfAlgCat.Hom.mapPointsFunctor_app_injective_of_surjective f' hf
      (CommAlgCat.of k K)
    have hmap :
        (CommHopfAlgCat.Hom.mapPointsFunctor f').app (CommAlgCat.of k K)
            (Point.unipotentPart k H₂ K g) = 1 := by
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
      simp only [pointsFunctor_obj]
      dsimp [f']
      rw [← BialgHom.mapDomain_apply]
      exact hg
    exact hmap.trans (map_one _).symm
  · intro hg
    simpa only [BialgHom.mapDomain_apply] using hg.mapDomain f

end HopfAlgebra
end TauCeti
