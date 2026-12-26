/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.Algebra.AlgebraicGroup.Smooth.Points
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.Group.Hom.Lift.Cocycle
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FinitelyGenerated

/-!
# Rigidity of homomorphisms with vanishing first adjoint cohomology

Let `G` be an affine group over a field `k` with finite-dimensional cotangent space at the identity,
let `Γ` be a finitely generated group and `ρ : Γ → G(k)` a homomorphism with `H¹(Γ, ad ρ) = 0`.
Then `ρ` has no nontrivial deformations over square-zero ideals: two homomorphisms `Γ → G(R)` that
agree with `ρ` modulo an ideal `I` with `I² = 0` are conjugate by a point of `G(R)` that is trivial
modulo `I`. The main theorem is `TauCeti.HopfAlgebra.exists_conj_of_subsingleton_H1`.

If `G` is formally smooth, then a homomorphism `Γ → G(R)` whose reduction modulo `I` is conjugate to
`ρ` by a point `g₀` of `G(R ⧸ I)` is itself conjugate to `ρ`, by a point of `G(R)` that lifts `g₀`.
This is `TauCeti.HopfAlgebra.exists_mapValue_eq_and_eq_conj_of_subsingleton_H1`.

The ring `R` and the ideal `I` are arbitrary. In particular `I` can have infinite dimension over
`k`, and this is where `Γ` has to be finitely generated.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.2.
-/

public section

open TauCeti HopfAlgebra WithConv Coalgebra
open TauCeti.Bialgebra (CotangentSpace cotangentMap)
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u

variable {k H R Γ : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing R]
  [Algebra k R] [Group Γ]

variable {I : Ideal R} (hI : I * I ≤ ⊥)

/-- The tangent vector `L ∘ x` of a point `x` of `G(R)_I` and a linear form `L` on `I`. -/
private noncomputable def coord (L : I →ₗ[k] k) (x : congruenceSubgroup k H I) :
    Derivation k H (Bialgebra.CounitAlgebra k H k) :=
  Derivation.cotangentLinearEquiv (L ∘ₗ (congruenceSubgroupEquivCotangentHom k H hI x).toAdd)

private theorem coord_mul (L : I →ₗ[k] k) (x y : congruenceSubgroup k H I) :
    coord hI L (x * y) = coord hI L x + coord hI L y := by
  have h : (congruenceSubgroupEquivCotangentHom k H hI (x * y)).toAdd =
      (congruenceSubgroupEquivCotangentHom k H hI x).toAdd +
        (congruenceSubgroupEquivCotangentHom k H hI y).toAdd := by simp
  simp only [coord, h, LinearMap.comp_add, map_add]

private theorem coord_inv (L : I →ₗ[k] k) (x : congruenceSubgroup k H I) :
    coord hI L x⁻¹ = -coord hI L x := by
  have h : (congruenceSubgroupEquivCotangentHom k H hI x⁻¹).toAdd =
      -(congruenceSubgroupEquivCotangentHom k H hI x).toAdd := by simp
  simp only [coord, h, LinearMap.comp_neg, map_neg]

private theorem coord_ext {ι : Type*} (b : Module.Basis ι k I) {x y : congruenceSubgroup k H I}
    (h : ∀ i, coord hI (b.coord i) x = coord hI (b.coord i) y) : x = y := by
  refine (congruenceSubgroupEquivCotangentHom k H hI).injective
    (Multiplicative.toAdd.injective (LinearMap.ext fun v => b.ext_elem fun i => ?_))
  have hi := h i
  unfold coord at hi
  exact LinearMap.congr_fun (Derivation.cotangentLinearEquiv.injective hi) v

/-- Conjugation by a point `p` of `G(k)` acts on the tangent vectors by `Ad p`. -/
private theorem coord_conjNormal (L : I →ₗ[k] k) (p : WithConv (H →ₐ[k] k))
    (x : congruenceSubgroup k H I) :
    coord hI L (MulAut.conjNormal (AlgHom.mapValue (H := H) (Algebra.ofId k R) p) x) =
      Derivation.adjointRepresentation k H k p (coord hI L x) := by
  obtain ⟨L', hL'⟩ := LinearMap.exists_extend (p := I.restrictScalars k) L
  let D (y : congruenceSubgroup k H I) : H →ₗ[k] R := (I.restrictScalars k).subtype ∘ₗ
    (congruenceSubgroupEquivCotangentHom k H hI y).toAdd ∘ₗ cotangentMap k H
  let e : Bialgebra.CounitAlgebra k H k →ₐ[k] k :=
    (Bialgebra.CounitAlgebra.algEquivSelf k H k).toAlgHom
  have hD (y : congruenceSubgroup k H I) : L' ∘ₗ D y =
      e.toLinearMap ∘ₗ (coord hI L y : H →ₗ[k] Bialgebra.CounitAlgebra k H k) := by
    refine LinearMap.ext fun h => Eq.trans ?_ (Derivation.algEquivSelf_cotangentLinearEquiv_apply
      (R := k) (A := H) (B := k) _ h).symm
    exact LinearMap.congr_fun hL'
      ((congruenceSubgroupEquivCotangentHom k H hI y).toAdd (cotangentMap k H h))
  have hp (q : WithConv (H →ₐ[k] k)) :
      (AlgHom.mapValue (H := H) (Algebra.ofId k R) q).ofConv.toLinearMap =
        Algebra.linearMap k R ∘ₗ q.ofConv.toLinearMap := by
    refine LinearMap.ext fun h => ?_
    simp [AlgHom.mapValue_apply]
  have he (q : WithConv (H →ₐ[k] k)) :
      e.toLinearMap ∘ₗ (Derivation.pointInCounitAlgebra k q).ofConv.toLinearMap =
        q.ofConv.toLinearMap :=
    LinearMap.ext fun h => (Bialgebra.CounitAlgebra.algEquivSelf_apply k H k _).trans
      (Derivation.pointInCounitAlgebra_apply k q h)
  -- The conjugate in terms of `D`.
  have h0 : D (MulAut.conjNormal (AlgHom.mapValue (H := H) (Algebra.ofId k R) p) x) =
      (toConv (Algebra.linearMap k R ∘ₗ p.ofConv.toLinearMap) * toConv (D x) *
        toConv (Algebra.linearMap k R ∘ₗ (p⁻¹).ofConv.toLinearMap)).ofConv := by
    rw [← hp, ← hp, map_inv]
    exact congruenceSubgroupEquivCotangentHom_conjNormal hI _ x
  -- Its image under the linear form.
  have h1 : L' ∘ₗ D (MulAut.conjNormal (AlgHom.mapValue (H := H) (Algebra.ofId k R) p) x) =
      (toConv p.ofConv.toLinearMap * toConv (L' ∘ₗ D x) *
        toConv (p⁻¹).ofConv.toLinearMap).ofConv := by
    simp only [h0, LinearMap.comp_convMul_algebraLinearMap_comp,
      LinearMap.comp_algebraLinearMap_comp_convMul, Algebra.linearMap_self, LinearMap.id_comp,
      toConv_ofConv]
  -- The adjoint action in the same form.
  have h2 : e.toLinearMap ∘ₗ
      (toConv (Derivation.pointInCounitAlgebra k p).ofConv.toLinearMap *
        toConv (coord hI L x : H →ₗ[k] Bialgebra.CounitAlgebra k H k) *
        toConv ((Derivation.pointInCounitAlgebra k p)⁻¹).ofConv.toLinearMap).ofConv =
      (toConv p.ofConv.toLinearMap * toConv (L' ∘ₗ D x) *
        toConv (p⁻¹).ofConv.toLinearMap).ofConv := by
    simp only [LinearMap.algHom_comp_convMul_distrib, toConv_ofConv, ← map_inv, he, hD]
  refine Derivation.ext fun a => (Bialgebra.CounitAlgebra.algEquivSelf k H k).injective ?_
  rw [Derivation.adjointRepresentation_apply, Derivation.adDerivation_apply]
  exact LinearMap.congr_fun ((hD _).symm.trans (h1.trans h2.symm)) a

private theorem finite_support_coord [Module.Finite k (CotangentSpace k H)] {ι : Type*}
    (b : Module.Basis ι k I) (x : congruenceSubgroup k H I) :
    (Function.support fun i => coord hI (b.coord i) x).Finite := by
  classical
  let F : CotangentSpace k H →ₗ[k] I := (congruenceSubgroupEquivCotangentHom k H hI x).toAdd
  obtain ⟨f, hf⟩ := (LinearMap.finsuppLinearMap_bijective_of_moduleFinite (R := k)
    (M := CotangentSpace k H) (N := k) (ι := ι) (S := k)).surjective (b.repr.toLinearMap ∘ₗ F)
  refine f.support.finite_toSet.subset fun i hi => Finsupp.mem_support_iff.2 fun h => hi ?_
  have h0 : b.coord i ∘ₗ F = 0 := by
    refine LinearMap.ext fun v => ?_
    have := DFunLike.congr_fun (LinearMap.congr_fun hf v) i
    simpa [h] using this.symm
  simp only [F] at h0
  simp only [coord, h0, map_zero]

/-- Finitely many tangent vectors are the coordinates of a point of `G(R)_I`. -/
private theorem exists_coord_eq {ι : Type*} (b : Module.Basis ι k I)
    (a : ι →₀ Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ∃ g : congruenceSubgroup k H I, ∀ i, coord hI (b.coord i) g = a i := by
  classical
  let G₀ : CotangentSpace k H →ₗ[k] I := b.repr.symm.toLinearMap ∘ₗ
    LinearMap.finsuppLinearMap k (a.mapRange Derivation.cotangentLinearEquiv.symm (map_zero _))
  have hG₀ (i) : b.coord i ∘ₗ G₀ = Derivation.cotangentLinearEquiv.symm (a i) := by
    refine LinearMap.ext fun v => ?_
    simp [G₀, Module.Basis.coord_apply]
  refine ⟨(congruenceSubgroupEquivCotangentHom k H hI).symm (Multiplicative.ofAdd G₀), fun i => ?_⟩
  simp only [coord, MulEquiv.apply_symm_apply, toAdd_ofAdd, hG₀, LinearEquiv.apply_symm_apply]

include hI in
/-- A crossed homomorphism from `Γ` to `G(R)_I` is principal when `H¹(Γ, ad ρ) = 0`. -/
private theorem exists_eq_mul_conjNormal_inv [Group.FG Γ] [Module.Finite k (CotangentSpace k H)]
    (ρ : Γ →* WithConv (H →ₐ[k] k))
    [Subsingleton (groupCohomology.H1 (Rep.of ((Derivation.adjointRepresentation k H k).comp ρ)))]
    (u : Γ → congruenceSubgroup k H I)
    (hu : ∀ γ δ, u (γ * δ) =
      u γ * MulAut.conjNormal (AlgHom.mapValue (H := H) (Algebra.ofId k R) (ρ γ)) (u δ)) :
    ∃ g : congruenceSubgroup k H I, ∀ γ, u γ =
      g * (MulAut.conjNormal (AlgHom.mapValue (H := H) (Algebra.ofId k R) (ρ γ)) g)⁻¹ := by
  let b := Module.Free.chooseBasis k I
  have hc (γ δ : Γ) (i : Module.Free.ChooseBasisIndex k I) :
      coord hI (b.coord i) (u (γ * δ)) =
        (Derivation.adjointRepresentation k H k).comp ρ γ (coord hI (b.coord i) (u δ)) +
          coord hI (b.coord i) (u γ) := by
    rw [hu, coord_mul, coord_conjNormal, add_comm, MonoidHom.comp_apply]
  obtain ⟨a, ha⟩ := groupCohomology.exists_finsupp_eq_sub_of_subsingleton_H1
    ((Derivation.adjointRepresentation k H k).comp ρ) (fun γ i => coord hI (b.coord i) (u γ))
    (fun γ => finite_support_coord hI b (u γ)) hc
  obtain ⟨g, hg⟩ := exists_coord_eq hI b (-a)
  refine ⟨g, fun γ => coord_ext hI b fun i => ?_⟩
  have h : coord hI (b.coord i) (u γ) =
      Derivation.adjointRepresentation k H k (ρ γ) (a i) - a i := by
    simpa only [MonoidHom.comp_apply] using ha γ i
  have hgi : coord hI (b.coord i) g = -a i := by rw [hg i, neg_apply]
  simp only [h, coord_mul, coord_inv, coord_conjNormal, hgi, map_neg, neg_neg, neg_add_eq_sub]

/-- Let `Γ` be a finitely generated group and `ρ : Γ → G(k)` a homomorphism with
`H¹(Γ, ad ρ) = 0`, where `G` is an affine group over a field `k` with finite-dimensional cotangent
space at the identity. Let `I` be an ideal of square zero in a `k`-algebra `R`, and let
`σ τ : Γ → G(R)` be homomorphisms that agree with `ρ` modulo `I`. Then `τ` is the conjugate of `σ`
by a point of `G(R)` that is trivial modulo `I`. -/
theorem exists_conj_of_subsingleton_H1 [Group.FG Γ] [Module.Finite k (CotangentSpace k H)]
    (ρ : Γ →* WithConv (H →ₐ[k] k))
    [Subsingleton (groupCohomology.H1 (Rep.of ((Derivation.adjointRepresentation k H k).comp ρ)))]
    (hI : I * I ≤ ⊥) (σ τ : Γ →* WithConv (H →ₐ[k] R))
    (hσ : (AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I)).comp σ =
      (AlgHom.mapValue (H := H) (Algebra.ofId k (R ⧸ I))).comp ρ)
    (hτ : (AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I)).comp τ =
      (AlgHom.mapValue (H := H) (Algebra.ofId k (R ⧸ I))).comp ρ) :
    ∃ g ∈ congruenceSubgroup k H I, ∀ γ, τ γ = g * σ γ * g⁻¹ := by
  have hσc (γ : Γ) : AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) (σ γ) =
      AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I)
        (AlgHom.mapValue (H := H) (Algebra.ofId k R) (ρ γ)) := by
    rw [AlgHom.mapValue_mapValue_ofId]
    exact DFunLike.congr_fun hσ γ
  -- `τ` is a crossed cocycle for conjugation through `σ`, with values in the congruence subgroup.
  have hK : congruenceSubgroup k H I = (AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I)).ker :=
    Subgroup.ext fun _ => mem_congruenceSubgroup_iff_mapValue_eq_one
  let c := (MonoidHom.LiftThrough.crossedCocycleEquiv hK (φ₀ := σ) hσ).symm ⟨τ, hτ⟩
  obtain ⟨g, hg⟩ := exists_eq_mul_conjNormal_inv hI ρ c fun γ δ => by
    rw [← conjNormal_eq_of_mapValue_eq hI (hσc γ)]
    exact c.apply_mul γ δ
  have hc : c = g • 1 := CrossedCocycle.ext fun γ => by
    rw [hg γ, CrossedCocycle.smul_apply, CrossedCocycle.one_apply, mul_one, MonoidHom.comp_apply,
      ← conjNormal_eq_of_mapValue_eq hI (hσc γ)]
  refine ⟨g, g.property, fun γ => ?_⟩
  have h := congrArg (fun d => (MonoidHom.LiftThrough.crossedCocycleEquiv hK hσ d).val γ) hc
  simp only [c, Equiv.apply_symm_apply] at h
  rw [MonoidHom.LiftThrough.crossedCocycleEquiv_smul,
    MonoidHom.LiftThrough.crossedCocycleEquiv_one,
    MonoidHom.LiftThrough.conjugation_coe_smul_apply] at h
  exact h

/-- Let `Γ` be a finitely generated group and `ρ : Γ → G(k)` a homomorphism with
`H¹(Γ, ad ρ) = 0`, where `G` is a formally smooth affine group over a field `k` with
finite-dimensional cotangent space at the identity. Let `I` be an ideal of square zero in a
`k`-algebra `R`, and let `σ : Γ → G(R)` be a homomorphism whose reduction modulo `I` is the
conjugate of `ρ` by a point `g₀` of `G(R ⧸ I)`. Then `g₀` lifts to a point `g` of `G(R)` such that
`σ` is the conjugate of `ρ` by `g`. -/
theorem exists_mapValue_eq_and_eq_conj_of_subsingleton_H1 [Group.FG Γ]
    [Module.Finite k (CotangentSpace k H)] [Algebra.FormallySmooth k H]
    (ρ : Γ →* WithConv (H →ₐ[k] k))
    [Subsingleton (groupCohomology.H1 (Rep.of ((Derivation.adjointRepresentation k H k).comp ρ)))]
    (hI : I * I ≤ ⊥) (σ : Γ →* WithConv (H →ₐ[k] R)) (g₀ : WithConv (H →ₐ[k] R ⧸ I))
    (hσ : ∀ γ, AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) (σ γ) =
      g₀ * AlgHom.mapValue (H := H) (Algebra.ofId k (R ⧸ I)) (ρ γ) * g₀⁻¹) :
    ∃ g : WithConv (H →ₐ[k] R), AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) g = g₀ ∧
      ∀ γ, σ γ = g * AlgHom.mapValue (H := H) (Algebra.ofId k R) (ρ γ) * g⁻¹ := by
  have hker : IsNilpotent (RingHom.ker (Ideal.Quotient.mkₐ k I : R →+* R ⧸ I)) :=
    ⟨2, by rw [Ideal.Quotient.mkₐ_ker, pow_two]; exact le_bot_iff.1 hI⟩
  obtain ⟨g₁, rfl⟩ := AlgHom.mapValue_surjective_of_formallySmooth (H := H)
    (Ideal.Quotient.mkₐ_surjective k I) hker g₀
  -- The conjugate of `σ` by `g₁⁻¹` agrees with `ρ` modulo `I`.
  obtain ⟨g, hg, h⟩ := exists_conj_of_subsingleton_H1 ρ hI
    ((AlgHom.mapValue (H := H) (Algebra.ofId k R)).comp ρ)
    ((MulAut.conj g₁⁻¹).toMonoidHom.comp σ)
    (MonoidHom.ext fun γ => AlgHom.mapValue_mapValue_ofId _ _)
    (MonoidHom.ext fun γ => by
      simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        MulAut.conj_apply, inv_inv]
      simp only [map_mul, map_inv, hσ]
      group)
  refine ⟨g₁ * g, ?_, fun γ => ?_⟩
  · rw [map_mul, mem_congruenceSubgroup_iff_mapValue_eq_one.1 hg, mul_one]
  · have hγ : g₁⁻¹ * σ γ * g₁ = g * AlgHom.mapValue (H := H) (Algebra.ofId k R) (ρ γ) * g⁻¹ := by
      simpa using h γ
    rw [mul_inv_rev, ← mul_assoc, mul_assoc g₁ g, mul_assoc g₁, ← hγ]
    group

end TauCeti.HopfAlgebra
