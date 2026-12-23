/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FinitelyGenerated

/-!
# Rigidity of homomorphisms with vanishing first adjoint cohomology

Let `G` be an affine group over a field `k` with finite-dimensional cotangent space at the identity,
let `Γ` be a finitely generated group and `ρ : Γ → G(k)` a homomorphism with `H¹(Γ, ad ρ) = 0`.
Then `ρ` has no nontrivial deformations over square-zero ideals: two homomorphisms `Γ → G(R)` that
agree with `ρ` modulo an ideal `I` with `I² = 0` are conjugate by a point of `G(R)` that is trivial
modulo `I`. The main theorem is `TauCeti.HopfAlgebra.exists_conj_of_subsingleton_H1`.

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

/-- A linear form on `R` passes through left and right convolution with `k`-valued functionals. -/
private theorem comp_convMul_algebraMap (L : R →ₗ[k] k) (α β : H →ₗ[k] k) (f : H →ₗ[k] R) :
    L ∘ₗ (toConv (Algebra.linearMap k R ∘ₗ α) * toConv f *
        toConv (Algebra.linearMap k R ∘ₗ β)).ofConv =
      (toConv α * toConv (L ∘ₗ f) * toConv β).ofConv := by
  have hl (α : H →ₗ[k] k) (f : H →ₗ[k] R) :
      L ∘ₗ (toConv (Algebra.linearMap k R ∘ₗ α) * toConv f).ofConv =
        (toConv α * toConv (L ∘ₗ f)).ofConv := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.convMul_apply]
    induction comul (R := k) a using TensorProduct.inductionOn with
    | tmul x y => simp [← Algebra.smul_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hr (g : H →ₗ[k] R) (β : H →ₗ[k] k) :
      L ∘ₗ (toConv g * toConv (Algebra.linearMap k R ∘ₗ β)).ofConv =
        (toConv (L ∘ₗ g) * toConv β).ofConv := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.convMul_apply]
    induction comul (R := k) a using TensorProduct.inductionOn with
    | tmul x y =>
      simp [mul_comm (g x), ← Algebra.smul_def, mul_comm (L (g x))]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := hr (toConv (Algebra.linearMap k R ∘ₗ α) * toConv f).ofConv β
  rw [toConv_ofConv, hl, toConv_ofConv] at h
  exact h

variable {I : Ideal R} (hI : I * I ≤ ⊥)

/-- The point `x` is `1 + D`, where `D` is the linear map with values in `I` attached to `x`. -/
private theorem toConv_eq_one_add (x : congruenceSubgroup k H I) :
    toConv x.val.ofConv.toLinearMap = 1 + toConv ((I.restrictScalars k).subtype ∘ₗ
      (congruenceSubgroupEquivCotangentHom k H hI x).toAdd ∘ₗ cotangentMap k H) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun h => ?_)
  have h' := coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap hI x h
  simp only [ofConv_add, LinearMap.add_apply, AlgHom.toLinearMap_apply, LinearMap.convOne_apply]
  change x.val.ofConv h = algebraMap k R (counit h) +
    ((congruenceSubgroupEquivCotangentHom k H hI x).toAdd (cotangentMap k H h) : R)
  exact eq_add_of_sub_eq' h'.symm

/-- The linear map with values in `I` attached to a conjugate `g * x * g⁻¹`. -/
private theorem subtype_comp_conjNormal (g : WithConv (H →ₐ[k] R)) (x : congruenceSubgroup k H I) :
    (I.restrictScalars k).subtype ∘ₗ
        (congruenceSubgroupEquivCotangentHom k H hI (MulAut.conjNormal g x)).toAdd ∘ₗ
          cotangentMap k H =
      (toConv g.ofConv.toLinearMap * toConv ((I.restrictScalars k).subtype ∘ₗ
        (congruenceSubgroupEquivCotangentHom k H hI x).toAdd ∘ₗ cotangentMap k H) *
          toConv (g⁻¹).ofConv.toLinearMap).ofConv := by
  have h1 : toConv (MulAut.conjNormal g x).val.ofConv.toLinearMap =
      toConv g.ofConv.toLinearMap * toConv x.val.ofConv.toLinearMap *
        toConv (g⁻¹).ofConv.toLinearMap := by
    rw [MulAut.conjNormal_apply]
    simp only [AlgHom.toLinearMap_convMul]
  have h2 : toConv g.ofConv.toLinearMap * (1 : WithConv (H →ₗ[k] R)) *
      toConv (g⁻¹).ofConv.toLinearMap = 1 := by
    rw [mul_one, ← AlgHom.toLinearMap_convMul, mul_inv_cancel]
    refine WithConv.ofConv_injective (LinearMap.ext fun h => ?_)
    simp [LinearMap.convOne_apply]
  rw [toConv_eq_one_add hI (MulAut.conjNormal g x), toConv_eq_one_add hI x, mul_add,
    add_mul, h2] at h1
  exact congrArg ofConv (add_left_cancel h1)

/-- The tangent vector `L ∘ x` of a point `x` of `G(R)_I` and a linear form `L` on `I`. -/
private noncomputable def coord (L : I →ₗ[k] k) (x : congruenceSubgroup k H I) :
    Derivation k H (Bialgebra.CounitAlgebra k H k) :=
  Derivation.cotangentLinearEquiv (L ∘ₗ (congruenceSubgroupEquivCotangentHom k H hI x).toAdd)

private theorem algEquivSelf_coord_apply (L : I →ₗ[k] k) (x : congruenceSubgroup k H I) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf k H k (coord hI L x h) =
      L ((congruenceSubgroupEquivCotangentHom k H hI x).toAdd (cotangentMap k H h)) :=
  Derivation.algEquivSelf_cotangentLinearEquiv_apply (R := k) (A := H) (B := k) _ h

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
  let α (w : WithConv (H →ₐ[k] Bialgebra.CounitAlgebra k H k)) : H →ₗ[k] k :=
    (Bialgebra.CounitAlgebra.algEquivSelf k H k).toLinearMap ∘ₗ w.ofConv.toLinearMap
  have hD (y : congruenceSubgroup k H I) : L' ∘ₗ D y =
      e.toLinearMap ∘ₗ (coord hI L y : H →ₗ[k] Bialgebra.CounitAlgebra k H k) := by
    refine LinearMap.ext fun h => Eq.trans ?_ (algEquivSelf_coord_apply hI L y h).symm
    exact LinearMap.congr_fun hL'
      ((congruenceSubgroupEquivCotangentHom k H hI y).toAdd (cotangentMap k H h))
  have hp (q : WithConv (H →ₐ[k] k)) :
      (AlgHom.mapValue (H := H) (Algebra.ofId k R) q).ofConv.toLinearMap =
        Algebra.linearMap k R ∘ₗ q.ofConv.toLinearMap := by
    refine LinearMap.ext fun h => ?_
    simp [AlgHom.mapValue_apply]
  have hα (q : WithConv (H →ₐ[k] k)) :
      α (Derivation.pointInCounitAlgebra k q) = q.ofConv.toLinearMap :=
    LinearMap.ext fun h => (Bialgebra.CounitAlgebra.algEquivSelf_apply k H k _).trans
      (Derivation.pointInCounitAlgebra_apply k q h)
  refine Derivation.ext fun a => (Bialgebra.CounitAlgebra.algEquivSelf k H k).injective ?_
  -- the conjugate in terms of `D`, and its image under the linear form
  have h0 : D (MulAut.conjNormal (AlgHom.mapValue (H := H) (Algebra.ofId k R) p) x) =
      (toConv (AlgHom.mapValue (H := H) (Algebra.ofId k R) p).ofConv.toLinearMap * toConv (D x) *
        toConv ((AlgHom.mapValue (H := H) (Algebra.ofId k R) p)⁻¹).ofConv.toLinearMap).ofConv :=
    subtype_comp_conjNormal hI _ x
  have h1 := LinearMap.congr_fun (comp_convMul_algebraMap L' p.ofConv.toLinearMap
    (p⁻¹).ofConv.toLinearMap (D x)) a
  rw [← hp p, ← hp p⁻¹, map_inv, ← h0, hD, hD, ← hα p, ← hα p⁻¹, map_inv] at h1
  have h2 : e.toLinearMap ∘ₗ
      (toConv (Derivation.pointInCounitAlgebra k p).ofConv.toLinearMap *
        toConv (coord hI L x : H →ₗ[k] Bialgebra.CounitAlgebra k H k) *
        toConv ((Derivation.pointInCounitAlgebra k p)⁻¹).ofConv.toLinearMap).ofConv =
      (toConv (α (Derivation.pointInCounitAlgebra k p)) * toConv (e.toLinearMap ∘ₗ
        (coord hI L x : H →ₗ[k] Bialgebra.CounitAlgebra k H k)) *
          toConv (α (Derivation.pointInCounitAlgebra k p)⁻¹)).ofConv := by
    simp only [LinearMap.algHom_comp_convMul_distrib, toConv_ofConv]
    rfl
  rw [Derivation.adjointRepresentation_apply, Derivation.adDerivation_apply]
  exact h1.trans (LinearMap.congr_fun h2 a).symm

private theorem finite_support_coord [Module.Finite k (CotangentSpace k H)] {ι : Type*}
    (b : Module.Basis ι k I) (x : congruenceSubgroup k H I) :
    (Function.support fun i => coord hI (b.coord i) x).Finite := by
  classical
  let F : CotangentSpace k H →ₗ[k] I := (congruenceSubgroupEquivCotangentHom k H hI x).toAdd
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := CotangentSpace k H)
  refine (S.biUnion fun v => (b.repr (F v)).support).finite_toSet.subset fun i hi => ?_
  by_contra h
  have h0 : b.coord i ∘ₗ F = 0 := by
    refine LinearMap.ext_on hS fun v hv => ?_
    by_contra h'
    exact h (Finset.mem_biUnion.2 ⟨v, hv, Finsupp.mem_support_iff.2 h'⟩)
  refine hi ?_
  change Derivation.cotangentLinearEquiv (b.coord i ∘ₗ F) = 0
  rw [h0, map_zero]

/-- Finitely many tangent vectors are the coordinates of a point of `G(R)_I`. -/
private theorem exists_coord_eq {ι : Type*} (b : Module.Basis ι k I)
    (a : ι →₀ Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ∃ g : congruenceSubgroup k H I, ∀ i, coord hI (b.coord i) g = a i := by
  classical
  let G₀ : CotangentSpace k H →ₗ[k] I :=
    ∑ j ∈ a.support, (Derivation.cotangentLinearEquiv.symm (a j)).smulRight (b j)
  have hG₀ (i) : b.coord i ∘ₗ G₀ = Derivation.cotangentLinearEquiv.symm (a i) := by
    refine LinearMap.ext fun v => ?_
    have h : G₀ v = Finsupp.linearCombination k b
        (Finsupp.onFinset a.support (fun j => Derivation.cotangentLinearEquiv.symm (a j) v)
          fun j hj => Finsupp.mem_support_iff.2 fun h => hj (by simp [h])) := by
      rw [Finsupp.linearCombination_apply, Finsupp.onFinset_sum _ (by simp)]
      simp [G₀, LinearMap.sum_apply]
    simp [h, Module.Basis.coord_apply]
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
      Derivation.adjointRepresentation k H k (ρ γ) (a i) - a i := ha γ i
  have hgi : coord hI (b.coord i) g = -a i := by rw [hg i, neg_apply]
  rw [h, coord_mul, coord_inv, coord_conjNormal, hgi, map_neg, neg_neg, neg_add_eq_sub]

include hI in
/-- Points of `G(R)` with the same reduction modulo `I` act in the same way on `G(R)_I`. -/
private theorem conjNormal_eq_of_mapValue_eq {g c : WithConv (H →ₐ[k] R)}
    (h : AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) g =
      AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) c) (x : congruenceSubgroup k H I) :
    MulAut.conjNormal g x = MulAut.conjNormal c x := by
  let n : congruenceSubgroup k H I := ⟨g * c⁻¹, by
    rw [mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_inv, h, mul_inv_cancel]⟩
  let y : congruenceSubgroup k H I := MulAut.conjNormal c x
  have hn : n * y = y * n :=
    (congruenceSubgroupEquivCotangentHom k H hI).injective (by rw [map_mul, map_mul, mul_comm])
  have hg : g = n.val * c := (inv_mul_cancel_right g c).symm
  have hy : MulAut.conjNormal n.val y = y := Subtype.ext <| by
    rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
    exact congrArg Subtype.val hn
  rw [hg, map_mul, MulAut.mul_apply]
  exact hy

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
  have hστ (γ : Γ) : AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) (τ γ) =
      AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) (σ γ) :=
    DFunLike.congr_fun (hτ.trans hσ.symm) γ
  have hσc (γ : Γ) : AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) (σ γ) =
      AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I)
        (AlgHom.mapValue (H := H) (Algebra.ofId k R) (ρ γ)) := by
    have hk : (Ideal.Quotient.mkₐ k I).comp (Algebra.ofId k R) = Algebra.ofId k (R ⧸ I) :=
      Subsingleton.elim _ _
    refine (DFunLike.congr_fun hσ γ).trans ?_
    rw [MonoidHom.comp_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply,
      ofConv_toConv, ← AlgHom.comp_assoc, hk]
  let u (γ : Γ) : congruenceSubgroup k H I := ⟨τ γ * (σ γ)⁻¹, by
    rw [mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_inv, hστ, mul_inv_cancel]⟩
  obtain ⟨g, hg⟩ := exists_eq_mul_conjNormal_inv hI ρ u fun γ δ => by
    rw [← conjNormal_eq_of_mapValue_eq hI (hσc γ)]
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, MulAut.conjNormal_apply]
    simp only [u, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  refine ⟨g, g.property, fun γ => mul_right_cancel (b := (σ γ)⁻¹) ?_⟩
  have h := congrArg Subtype.val (hg γ)
  rw [← conjNormal_eq_of_mapValue_eq hI (hσc γ), Subgroup.coe_mul, Subgroup.coe_inv,
    MulAut.conjNormal_apply] at h
  refine h.trans ?_
  simp only [mul_inv_rev, inv_inv, mul_assoc]

end TauCeti.HopfAlgebra
