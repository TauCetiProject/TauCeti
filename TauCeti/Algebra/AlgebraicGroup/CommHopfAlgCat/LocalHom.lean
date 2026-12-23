/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.AlgebraicGroup.FaithfullyFlatDescent

/-!
# Homomorphisms of affine groups given locally for the faithfully flat topology

Let `H` and `K` be commutative Hopf algebras over a commutative ring `R`. A homomorphism of affine
groups `Spec H → Spec K` is often described only on some points: those `p : H → A` which admit an
auxiliary datum over `A`, such as a splitting of a form or a square root of a unit. The description
is a relation `r` between points of `Spec H` and points of `Spec K` with values in the same
`R`-algebra. This file shows that such a relation comes from a unique homomorphism when it is
natural in the algebra, single-valued, multiplicative, and defined at the generic point of `Spec H`
after a faithfully flat extension.

The value at the generic point is defined over a faithfully flat `H`-algebra `B`, and its two
pullbacks to `B ⊗[H] B` agree since `r` is natural and single-valued, so it descends to an algebra
morphism `K → H`. Every point of `Spec H` is a specialization of the generic one, so this morphism
describes `r` everywhere, and multiplicativity can be checked after faithfully flat extensions.

## Main results

* `TauCeti.CommHopfAlgCat.exists_forall_mapDomain_eq_of_local`: existence of the homomorphism.
* `TauCeti.CommHopfAlgCat.eq_of_forall_mapDomain_eq_of_local`: uniqueness.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, for faithfully flat descent.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R}
  {r : ∀ (A : Type u) [CommRing A] [Algebra R A],
    WithConv (H →ₐ[R] A) → WithConv (K →ₐ[R] A) → Prop}

/-- If `r` relates the generic point of `Spec H` over `B` to the point `k`, then `k` descends. -/
private theorem exists_descends
    (map : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
      {p : WithConv (H →ₐ[R] A)} {k : WithConv (K →ₐ[R] A)}, r A p k →
        r B (AlgHom.mapValue (H := H) φ p) (AlgHom.mapValue (H := K) φ k))
    (unique : ∀ {A : Type u} [CommRing A] [Algebra R A] {p : WithConv (H →ₐ[R] A)}
      {k k' : WithConv (K →ₐ[R] A)}, r A p k → r A p k' → k = k')
    {B : Type u} [CommRing B] [Algebra R B] [Algebra H B] [IsScalarTower R H B]
    [Module.FaithfullyFlat H B] {k : WithConv (K →ₐ[R] B)}
    (hk : r B (toConv (IsScalarTower.toAlgHom R H B)) k) :
    ∃ f : K →ₐ[R] H, (IsScalarTower.toAlgHom R H B).comp f = k.ofConv := by
  have hmem : k ∈ AlgHom.descentSubgroup (R := R) (H := K) H B := by
    rw [AlgHom.mem_descentSubgroup_iff_apply]
    let l : B →ₐ[R] B ⊗[H] B :=
      (Algebra.TensorProduct.includeLeft : B →ₐ[H] B ⊗[H] B).restrictScalars R
    let l' : B →ₐ[R] B ⊗[H] B :=
      (Algebra.TensorProduct.includeRight : B →ₐ[H] B ⊗[H] B).restrictScalars R
    have hl : AlgHom.mapValue (H := H) l (toConv (IsScalarTower.toAlgHom R H B)) =
        AlgHom.mapValue (H := H) l' (toConv (IsScalarTower.toAlgHom R H B)) := by
      rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply]
      refine congrArg toConv (AlgHom.ext fun x ↦ ?_)
      exact ((Algebra.TensorProduct.includeLeft : B →ₐ[H] B ⊗[H] B).commutes x).trans
        ((Algebra.TensorProduct.includeRight : B →ₐ[H] B ⊗[H] B).commutes x).symm
    have h := unique (map l hk) (hl ▸ map l' hk)
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply] at h
    exact fun x ↦ DFunLike.congr_fun (toConv_injective h) x
  refine ⟨((AlgHom.faithfullyFlatDescentMulEquiv (R := R) (H := K) H B).symm ⟨k, hmem⟩).ofConv, ?_⟩
  exact congrArg ofConv
    (AlgHom.mapValue_faithfullyFlatDescentMulEquiv_symm_apply (R := R) (H := K) H B ⟨k, hmem⟩)

/-- Every point is related, after an injective extension of its value algebra, to its composite
with the descended morphism. -/
private theorem exists_injective_map
    (map : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
      {p : WithConv (H →ₐ[R] A)} {k : WithConv (K →ₐ[R] A)}, r A p k →
        r B (AlgHom.mapValue (H := H) φ p) (AlgHom.mapValue (H := K) φ k))
    {B : Type u} [CommRing B] [Algebra R B] [Algebra H B] [IsScalarTower R H B]
    [Module.FaithfullyFlat H B] {f : K →ₐ[R] H}
    (hf : r B (toConv (IsScalarTower.toAlgHom R H B))
      (toConv ((IsScalarTower.toAlgHom R H B).comp f)))
    {A : Type u} [CommRing A] [Algebra R A] (p : WithConv (H →ₐ[R] A)) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (φ : A →ₐ[R] C), Function.Injective φ ∧
      r C (AlgHom.mapValue (H := H) φ p)
        (AlgHom.mapValue (H := K) φ (toConv (p.ofConv.comp f))) := by
  let _ : Algebra H A := p.ofConv.toRingHom.toAlgebra
  have : IsScalarTower R H A := .of_algebraMap_eq fun x ↦ (p.ofConv.commutes x).symm
  let φ : A →ₐ[R] A ⊗[H] B := IsScalarTower.toAlgHom R A (A ⊗[H] B)
  let ψ : B →ₐ[R] A ⊗[H] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[H] A ⊗[H] B).restrictScalars R
  have hφψ : ψ.comp (IsScalarTower.toAlgHom R H B) = φ.comp p.ofConv := AlgHom.ext fun x ↦
    ((Algebra.TensorProduct.includeRight : B →ₐ[H] A ⊗[H] B).commutes x).trans
      (IsScalarTower.algebraMap_apply H A (A ⊗[H] B) x)
  refine ⟨A ⊗[H] B, inferInstance, inferInstance, φ,
    FaithfulSMul.algebraMap_injective A (A ⊗[H] B), ?_⟩
  have h := map ψ hf
  rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv, hφψ,
    ← AlgHom.comp_assoc, hφψ, AlgHom.comp_assoc] at h
  rwa [AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv]

/-- Composition of points with the descended morphism is multiplicative. -/
private theorem toConv_mul_comp
    (map : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
      {p : WithConv (H →ₐ[R] A)} {k : WithConv (K →ₐ[R] A)}, r A p k →
        r B (AlgHom.mapValue (H := H) φ p) (AlgHom.mapValue (H := K) φ k))
    (unique : ∀ {A : Type u} [CommRing A] [Algebra R A] {p : WithConv (H →ₐ[R] A)}
      {k k' : WithConv (K →ₐ[R] A)}, r A p k → r A p k' → k = k')
    (mul : ∀ {A : Type u} [CommRing A] [Algebra R A] {p p' : WithConv (H →ₐ[R] A)}
      {k k' : WithConv (K →ₐ[R] A)}, r A p k → r A p' k' → r A (p * p') (k * k'))
    {f : K →ₐ[R] H}
    (hf : ∀ {A : Type u} [CommRing A] [Algebra R A] (p : WithConv (H →ₐ[R] A)),
      ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (φ : A →ₐ[R] C), Function.Injective φ ∧
        r C (AlgHom.mapValue (H := H) φ p)
          (AlgHom.mapValue (H := K) φ (toConv (p.ofConv.comp f))))
    {A : Type u} [CommRing A] [Algebra R A] (p p' : WithConv (H →ₐ[R] A)) :
    (toConv ((p * p').ofConv.comp f) : WithConv (K →ₐ[R] A)) =
      toConv (p.ofConv.comp f) * toConv (p'.ofConv.comp f) := by
  have hcomp {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
      (φ : B →ₐ[R] C) (x : WithConv (H →ₐ[R] B)) :
      AlgHom.mapValue (H := K) φ (toConv (x.ofConv.comp f)) =
        toConv ((AlgHom.mapValue (H := H) φ x).ofConv.comp f) := by
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv,
      AlgHom.comp_assoc]
  -- extend the value algebra until `p`, `p'` and `p p'` are all related to their composites
  obtain ⟨A₁, _, _, φ₁, hφ₁, h₁⟩ := hf p
  obtain ⟨A₂, _, _, φ₂, hφ₂, h₂⟩ := hf (AlgHom.mapValue (H := H) φ₁ p')
  obtain ⟨A₃, _, _, φ₃, hφ₃, h₃⟩ :=
    hf (AlgHom.mapValue (H := H) φ₂ (AlgHom.mapValue (H := H) φ₁ (p * p')))
  apply AlgHom.mapValue_injective (H := K) hφ₁
  apply AlgHom.mapValue_injective (H := K) hφ₂
  apply AlgHom.mapValue_injective (H := K) hφ₃
  have h := mul (map φ₃ (map φ₂ h₁)) (map φ₃ h₂)
  simp only [← _root_.map_mul] at h
  simp only [hcomp] at h h₃
  have h' := unique h₃ (by simpa only [_root_.map_mul] using h)
  simp only [_root_.map_mul, hcomp] at h' ⊢
  exact h'

/-- **A homomorphism of affine groups given locally.** Let `r` be a relation between points of
`Spec H` and of `Spec K` with values in the same `R`-algebra, which is natural in the algebra,
single-valued and multiplicative. If the generic point of `Spec H` is related to some point of
`Spec K` over a faithfully flat `H`-algebra, there is a homomorphism `Spec H → Spec K` which sends
`p` to `k` whenever `r` relates `p` to `k`. -/
theorem exists_forall_mapDomain_eq_of_local
    (map : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
      {p : WithConv (H →ₐ[R] A)} {k : WithConv (K →ₐ[R] A)}, r A p k →
        r B (AlgHom.mapValue (H := H) φ p) (AlgHom.mapValue (H := K) φ k))
    (unique : ∀ {A : Type u} [CommRing A] [Algebra R A] {p : WithConv (H →ₐ[R] A)}
      {k k' : WithConv (K →ₐ[R] A)}, r A p k → r A p k' → k = k')
    (mul : ∀ {A : Type u} [CommRing A] [Algebra R A] {p p' : WithConv (H →ₐ[R] A)}
      {k k' : WithConv (K →ₐ[R] A)}, r A p k → r A p' k' → r A (p * p') (k * k'))
    (generic : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra H B)
      (_ : IsScalarTower R H B) (_ : Module.FaithfullyFlat H B) (k : WithConv (K →ₐ[R] B)),
      r B (toConv (IsScalarTower.toAlgHom R H B)) k) :
    ∃ f : K ⟶ H, ∀ (A : Type u) [CommRing A] [Algebra R A] (p : WithConv (H →ₐ[R] A))
      (k : WithConv (K →ₐ[R] A)), r A p k → BialgHom.mapDomain (A := A) f.hom p = k := by
  obtain ⟨B, _, _, _, _, _, k₀, hk₀⟩ := generic
  obtain ⟨f, hf⟩ := exists_descends map unique hk₀
  rw [← toConv_ofConv k₀, ← hf] at hk₀
  have hloc {A : Type u} [CommRing A] [Algebra R A] (p : WithConv (H →ₐ[R] A)) :=
    exists_injective_map map hk₀ p
  let F (A : Type u) [CommRing A] [Algebra R A] :
      HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A) →*
        HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R A) :=
    MonoidHom.mk' (fun p ↦ toConv (p.ofConv.comp f)) (toConv_mul_comp map unique mul hloc)
  have hF {A : Type u} [CommRing A] [Algebra R A] (p : WithConv (H →ₐ[R] A)) :
      F A p = toConv (p.ofConv.comp f) := rfl
  have hFmap {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
      (p : WithConv (H →ₐ[R] A)) :
      F B (AlgHom.mapValue (H := H) φ p) = AlgHom.mapValue (H := K) φ (F A p) := by
    rw [hF, hF, AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv,
      AlgHom.comp_assoc]
  let α : HopfAlgebra.pointsFunctor.{u, u, u} (R := R) (H := H) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := K) :=
    { app := fun A ↦ GrpCat.ofHom (F A)
      naturality := fun A B φ ↦ by
        ext p
        -- Evaluate categorical composition before rewriting the functor's action on points.
        change F B ((HopfAlgebra.pointsFunctor.map φ) p) =
          (HopfAlgebra.pointsFunctor.map φ) (F A p)
        exact (congrArg (F B) (HopfAlgebra.pointsFunctor_map_eq_mapValue φ p)).trans
          ((hFmap φ.hom p).trans (HopfAlgebra.pointsFunctor_map_eq_mapValue φ (F A p)).symm) }
  refine ⟨homOfPointsMap α, fun A _ _ p k hpk ↦ ?_⟩
  have h : BialgHom.mapDomain (A := A) (homOfPointsMap α).hom p = F A p :=
    congrArg (fun β ↦ β.app (CommAlgCat.of R A) p) (mapPointsFunctor_homOfPointsMap α)
  rw [h, hF]
  obtain ⟨C, _, _, φ, hφ, hC⟩ := hloc p
  exact AlgHom.mapValue_injective (H := K) hφ (unique hC (map φ hpk))

/-- **Uniqueness of a homomorphism given locally**: two homomorphisms `Spec H → Spec K` which agree
on every point at which `r` is defined are equal, if `r` is defined at the generic point of `Spec H`
over a faithfully flat `H`-algebra. -/
theorem eq_of_forall_mapDomain_eq_of_local
    (generic : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra H B)
      (_ : IsScalarTower R H B) (_ : Module.FaithfullyFlat H B) (k : WithConv (K →ₐ[R] B)),
      r B (toConv (IsScalarTower.toAlgHom R H B)) k)
    {f f' : K ⟶ H}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (p : WithConv (H →ₐ[R] A))
      (k : WithConv (K →ₐ[R] A)), r A p k →
        BialgHom.mapDomain (A := A) f.hom p = BialgHom.mapDomain (A := A) f'.hom p) :
    f = f' := by
  obtain ⟨B, _, _, _, _, _, k, hk⟩ := generic
  ext x
  have hx := DFunLike.congr_fun (congrArg ofConv (h B _ k hk)) x
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply] at hx
  exact FaithfulSMul.algebraMap_injective H B hx

end TauCeti.CommHopfAlgCat
