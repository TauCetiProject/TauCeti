/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Killing
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct

/-!
# The automorphism group of a finite-dimensional Lie algebra

Let `L` be a finite-dimensional Lie algebra over a field `K` of dimension `n`. Choosing a basis
identifies `L` with `Kⁿ`, transporting the standard representation of `GLₙ` to `L` and hence to
`Hom_K(L ⊗_K L, L)`. The stabilizer of the Lie bracket `β : L ⊗_K L →ₗ[K] L` in `GLₙ` is a closed
affine subgroup `Aut(L) ⊆ GLₙ`, defined by `TauCeti.GeneralLinear.lieAutomorphismHopfIdeal`.

Over any field `K`:

* Its `A`-points are the invertible linear transformations of `A ⊗_K L` that preserve the extended
  Lie bracket (`TauCeti.GeneralLinear.mem_quotientPointsSubgroup_lieAutomorphismHopfIdeal_iff`).
* Differentiating the stabilizer condition identifies the Lie algebra of `Aut(L)` with the Lie
  algebra `LieDerivation K L L` of derivations of `L`
  (`TauCeti.GeneralLinear.lieAutomorphismLieEquiv`).

Over an algebraically closed field `K`, taking the identity component yields a connected finite-type
affine group `Aut(L)°` (`TauCeti.GeneralLinear.lieAutomorphismIdentityComponent`). When `L` has
nondegenerate Killing form, every derivation of `L` is inner
(`LieDerivation.IsKilling.exists_eq_ad`), so `Lie(Aut(L)°) ≃ₗ⁅K⁆ L`
(`TauCeti.GeneralLinear.lieAutomorphismIdentityComponentCotangentLieEquiv`). In particular, every
finite-dimensional Lie algebra with nondegenerate Killing form over an algebraically closed field
is realized as the tangent Lie algebra of a connected finite-type affine algebraic group.

## Main declarations

* `TauCeti.GeneralLinear.lieAutomorphismComodule`: the `O(GLₙ)`-comodule structure on `L`.
* `TauCeti.GeneralLinear.lieAutomorphismHopfIdeal`: the Hopf ideal in `O(GLₙ)` cutting out `Aut(L)`.
* `TauCeti.GeneralLinear.mem_quotientPointsSubgroup_lieAutomorphismHopfIdeal_iff`:
  functor-of-points characterization of `Aut(L)`.
* `TauCeti.GeneralLinear.lieAutomorphismLieEquiv`: `Lie(Aut(L)) ≃ₗ⁅K⁆ LieDerivation K L L`.
* `TauCeti.GeneralLinear.lieAutomorphismGroup` and
  `TauCeti.GeneralLinear.lieAutomorphismIdentityComponent`: the bundled finite-type affine groups
  `Aut(L)` and `Aut(L)°`.
* `TauCeti.GeneralLinear.lieAutomorphismIdentityComponentCotangentLieEquiv`: when `L` has
  nondegenerate Killing form, `(CotangentSpace K Aut(L)°)* ≃ₗ⁅K⁆ L`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a, 10.a, and Chapter 10.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v

noncomputable section

section Definition

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- The basis equivalence `L ≃ₗ[K] Kⁿ` used to embed `Aut(L)` into `GLₙ`. -/
private def lieBasisEquiv : L ≃ₗ[K] (Fin (Module.finrank K L) → K) :=
  (Module.finBasis K L).equivFun

/-- The `O(GLₙ)`-comodule structure on `L`, transported from the standard comodule on `Kⁿ` via
`Module.finBasis K L`. -/
@[implicit_reducible]
def lieAutomorphismComodule :
    Comodule K (coordinateHopfAlgebra K (Module.finrank K L)) L :=
  let _ := standardComodule K (Module.finrank K L)
  Comodule.Transport (lieBasisEquiv K L).symm

/-- The Lie bracket of `L`, viewed as a linear map `L ⊗_K L →ₗ[K] L`. -/
private def lieBracketLinearMap : (L ⊗[K] L) →ₗ[K] L :=
  TensorProduct.lift <|
    LinearMap.mk₂ K (fun x y : L ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul

omit [FiniteDimensional K L] in
@[simp]
private theorem lieBracketLinearMap_tmul (x y : L) :
    lieBracketLinearMap K L (x ⊗ₜ[K] y) = ⁅x, y⁆ :=
  rfl

/-- **The defining Hopf ideal of `Aut(L)`.** It cuts out the stabilizer of the Lie bracket
`L ⊗_K L →ₗ[K] L` inside `GLₙ`, where `n = finrank K L`. -/
def lieAutomorphismHopfIdeal :
    HopfIdeal K (coordinateHopfAlgebra K (Module.finrank K L)) :=
  letI := lieAutomorphismComodule K L
  letI := Comodule.tensor (R := K) (C := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L) (N := L)
  letI := Comodule.linearHom (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L ⊗[K] L) (N := L)
  Comodule.stabilizerHopfIdeal K (coordinateHopfAlgebra K (Module.finrank K L))
    (lieBracketLinearMap K L)

private theorem lieAutomorphismHopfIdeal_def :
    lieAutomorphismHopfIdeal K L =
      (letI := lieAutomorphismComodule K L
       letI := Comodule.tensor (R := K) (C := coordinateHopfAlgebra K (Module.finrank K L))
         (M := L) (N := L)
       letI := Comodule.linearHom (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
         (M := L ⊗[K] L) (N := L)
       Comodule.stabilizerHopfIdeal K (coordinateHopfAlgebra K (Module.finrank K L))
         (lieBracketLinearMap K L)) :=
  rfl

/-- An `A`-point of `GLₙ` lies in `Aut(L)` if and only if its action on `A ⊗_K L` preserves the
extended Lie bracket. -/
theorem mem_quotientPointsSubgroup_lieAutomorphismHopfIdeal_iff
    {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {A : Type*} [CommRing A] [Algebra K A]
    (g : WithConv (coordinateHopfAlgebra K (Module.finrank K L) →ₐ[K] A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.of K (coordinateHopfAlgebra K (Module.finrank K L)))
        (lieAutomorphismHopfIdeal K L) (CommAlgCat.of K A) ↔
      letI := lieAutomorphismComodule K L
      ∀ u v : A ⊗[K] L,
        Comodule.endOfPoint L g.ofConv ⁅u, v⁆ =
          ⁅Comodule.endOfPoint L g.ofConv u, Comodule.endOfPoint L g.ofConv v⁆ := by
  let _ := lieAutomorphismComodule K L
  let _ := Comodule.tensor (R := K) (C := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L) (N := L)
  let _ := Comodule.linearHom (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L ⊗[K] L) (N := L)
  rw [lieAutomorphismHopfIdeal_def,
    Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint,
    Comodule.endOfPoint_linearHom_one_tmul_eq_iff]
  have hcompat (x y : A ⊗[K] L) :
      (lieBracketLinearMap K L).baseChange A
          ((TensorProduct.AlgebraTensorModule.distribBaseChange K A L L).symm (x ⊗ₜ[A] y)) =
        ⁅x, y⁆ := by
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [TensorProduct.add_tmul, map_add, add_lie, hx₁, hx₂]
    | tmul a₁ l₁ =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [TensorProduct.tmul_add, map_add, lie_add, hy₁, hy₂]
      | tmul a₂ l₂ =>
        simp [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
          LieAlgebra.ExtendScalars.bracket_tmul, mul_comm a₁ a₂]
  constructor
  · intro h u v
    have he := LinearMap.congr_fun h
      ((TensorProduct.AlgebraTensorModule.distribBaseChange K A L L).symm (u ⊗ₜ[A] v))
    have ht := LinearMap.congr_fun (Comodule.endOfPoint_tensor (V := L) (W := L) g.ofConv)
      (u ⊗ₜ[A] v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul] at he ht
    rw [hcompat, ← ht] at he
    rw [← he, hcompat]
  · intro h
    apply LinearMap.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ :=
      (TensorProduct.AlgebraTensorModule.distribBaseChange K A L L).symm.surjective z
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    | tmul u v =>
      have ht := LinearMap.congr_fun (Comodule.endOfPoint_tensor (V := L) (W := L) g.ofConv)
        (u ⊗ₜ[A] v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul] at ht
      simp only [LinearMap.comp_apply]
      rw [hcompat, ← ht, hcompat, h u v]

/-- Differentiating the linear-Hom comodule gives the commutator `[d • -, f]`. -/
private theorem differential_linearHom_apply {R H M N : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [AddCommGroup M] [Module R M] [Comodule R H M]
    [Module.Finite R M] [Module.Projective R M] [AddCommGroup N] [Module R N] [Comodule R H N]
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (f : M →ₗ[R] N) (m : M) :
    (letI := Comodule.linearHom (R := R) (H := H) (M := M) (N := N)
     Comodule.differential (R := R) (H := H) d f) m =
      Comodule.differential (R := R) (H := H) d (f m) -
        f (Comodule.differential (R := R) (H := H) d m) := by
  let _ := Comodule.dual R H M
  let _ := Comodule.tensor (R := R) (C := H) (M := Module.Dual R M) (N := N)
  let _ := Comodule.linearHom (R := R) (H := H) (M := M) (N := N)
  obtain ⟨t, rfl⟩ := (dualTensorHomEquiv R M N).surjective f
  have hd (u : Module.Dual R M ⊗[R] N) :
      (letI := Comodule.linearHom (R := R) (H := H) (M := M) (N := N)
       Comodule.differential (R := R) (H := H) d ((dualTensorHomEquiv R M N) u)) =
        (dualTensorHomEquiv R M N)
          (Comodule.differential (R := R) (H := H) (M := Module.Dual R M ⊗[R] N) d u) := by
    simp only [Comodule.differential_apply, Comodule.linearHom_coact,
      LinearEquiv.symm_apply_apply, LinearMap.tensorComponent_map,
      LinearMap.comp_id, ← toLinearMap_dualTensorHomEquiv]
    rfl
  rw [hd t]
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply]
    rw [hx, hy]
    abel
  | tmul φ n =>
    rw [Comodule.differential_tensor_tmul, map_add]
    simp only [LinearMap.add_apply, dualTensorHomEquiv_tmul, Comodule.differential_dual_apply,
      neg_smul, map_smul]
    abel

/-- The differentiated standard representation on `Kⁿ` acts by matrix multiplication with the
tangent matrix. -/
private theorem differential_standardComodule {K : Type u} [Field K] (n : ℕ)
    (d : Derivation K (coordinateHopfAlgebra K n)
      (Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K n) K)) :
    (letI := standardComodule K n
     Comodule.differential (R := K) (H := coordinateHopfAlgebra K n) (M := Fin n → K) d) =
      Matrix.mulVecLin (tangentMatrix n d) := by
  let _ := standardComodule K n
  apply LinearMap.ext
  intro v
  rw [Comodule.differential_apply, LinearMap.tensorComponent_def, standardComodule_coact]
  have h := LinearMap.congr_fun
    (rid_lTensor_comp_standardCoact K n
      ((Bialgebra.CounitAlgebra.algEquivSelf K (coordinateHopfAlgebra K n) K).toLinearMap ∘ₗ
        d.toLinearMap)) v
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe] at h
  rw [LinearMap.comp_apply, h, Matrix.mulVecLin_apply]
  congr 1
  ext i j
  simp only [tangentMatrix_apply, Matrix.of_apply]

section LieEquivSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differentiated action `d ↦ Comodule.differential d` identifies `Lie(GLₙ)` with
`End_K(L)`. -/
private def differentialEndLieEquiv {K : Type u} [Field K] {L : Type v}
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    Derivation K (coordinateHopfAlgebra K (Module.finrank K L))
        (Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K (Module.finrank K L)) K) ≃ₗ⁅K⁆
      Module.End K L :=
  letI := lieAutomorphismComodule K L
  have hcomp :
      (Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
          (M := L)).toLinearMap =
        ((lieBasisEquiv K L).symm.conj).toLinearMap ∘ₗ
          Matrix.toLin'.toLinearMap ∘ₗ
          (tangentLinearEquivMatrix (Module.finrank K L)).toLinearMap := by
    let _ := standardComodule K (Module.finrank K L)
    apply LinearMap.ext
    intro d
    ext x
    simp only [LieHom.coe_toLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.conj_apply, Matrix.toLin'_apply, tangentLinearEquivMatrix_apply]
    have htr := Comodule.differential_transport (R := K)
      (H := coordinateHopfAlgebra K (Module.finrank K L))
      (lieBasisEquiv K L).symm d x
    change Comodule.differential (R := K)
        (H := coordinateHopfAlgebra K (Module.finrank K L)) d x = _
    rw [htr]
    simp only [LinearEquiv.symm_symm]
    rw [differential_standardComodule]
    rfl
  LieEquiv.ofBijective
    (Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L)) (M := L))
    (by
      rw [← LieHom.coe_toLinearMap, hcomp]
      exact (lieBasisEquiv K L).symm.conj.bijective.comp
        (Matrix.toLin'.bijective.comp
          (tangentLinearEquivMatrix (Module.finrank K L)).bijective))

/-- A tangent vector `d` to `GLₙ` lies in the Lie algebra of `Aut(L)` if and only if its
differentiated action on `L` is a Lie derivation of `L`. -/
theorem mem_lieSubalgebra_lieAutomorphismHopfIdeal_iff
    {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (d : Derivation K (coordinateHopfAlgebra K (Module.finrank K L))
      (Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K (Module.finrank K L)) K)) :
    d ∈ (lieAutomorphismHopfIdeal K L).lieSubalgebra (B := K) ↔
      letI := lieAutomorphismComodule K L
      ∀ x y : L,
        Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
            d ⁅x, y⁆ =
          ⁅Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
              d x, y⁆ +
            ⁅x, Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
              d y⁆ := by
  let _ := lieAutomorphismComodule K L
  let _ := Comodule.tensor (R := K) (C := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L) (N := L)
  let _ := Comodule.linearHom (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L ⊗[K] L) (N := L)
  rw [lieAutomorphismHopfIdeal_def, Comodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff]
  constructor
  · intro h x y
    have hxy := LinearMap.congr_fun h (x ⊗ₜ[K] y)
    rw [differential_linearHom_apply, Comodule.differential_tensor_tmul, map_add,
      lieBracketLinearMap_tmul, lieBracketLinearMap_tmul, lieBracketLinearMap_tmul,
      LinearMap.zero_apply, sub_eq_zero] at hxy
    exact hxy
  · intro h
    apply TensorProduct.ext' fun x y ↦ ?_
    rw [differential_linearHom_apply, Comodule.differential_tensor_tmul, map_add,
      lieBracketLinearMap_tmul, lieBracketLinearMap_tmul, lieBracketLinearMap_tmul,
      LinearMap.zero_apply, sub_eq_zero]
    exact h x y

/-- **The Lie algebra of `Aut(L)`.** Differentiating the representation on `L` identifies the Lie
algebra of `Aut(L)` with the Lie algebra of derivations of `L`. -/
def lieAutomorphismLieEquiv :
    (lieAutomorphismHopfIdeal K L).lieSubalgebra (B := K) ≃ₗ⁅K⁆ LieDerivation K L L where
  toFun d :=
    letI := lieAutomorphismComodule K L
    { toLinearMap := Comodule.differential (R := K)
        (H := coordinateHopfAlgebra K (Module.finrank K L)) d.val
      leibniz' := fun x y ↦ by
        have h := (mem_lieSubalgebra_lieAutomorphismHopfIdeal_iff d.val).mp d.property x y
        change Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
            d.val ⁅x, y⁆ = _
        rw [h, ← lie_skew y (Comodule.differential (R := K)
          (H := coordinateHopfAlgebra K (Module.finrank K L)) d.val x)]
        abel }
  invFun D :=
    ⟨(differentialEndLieEquiv (K := K) (L := L)).symm (D : Module.End K L), by
      rw [mem_lieSubalgebra_lieAutomorphismHopfIdeal_iff]
      intro x y
      let _ := lieAutomorphismComodule K L
      have h : Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
            ((differentialEndLieEquiv (K := K) (L := L)).symm (D : Module.End K L)) =
          (D : Module.End K L) :=
        (differentialEndLieEquiv (K := K) (L := L)).apply_symm_apply (D : Module.End K L)
      simp only [h]
      simpa [add_comm] using D.apply_lie_eq_add x y⟩
  left_inv d := Subtype.ext <| by
    let _ := lieAutomorphismComodule K L
    exact (differentialEndLieEquiv (K := K) (L := L)).symm_apply_apply d.val
  right_inv D := LieDerivation.ext fun x ↦ by
    let _ := lieAutomorphismComodule K L
    have h := (differentialEndLieEquiv (K := K) (L := L)).apply_symm_apply (D : Module.End K L)
    exact LinearMap.congr_fun h x
  map_add' d₁ d₂ := LieDerivation.ext fun x ↦ by simp
  map_smul' c d := LieDerivation.ext fun x ↦ by simp
  map_lie' {d₁ d₂} := LieDerivation.ext fun x ↦ by
    let _ := lieAutomorphismComodule K L
    simp [LieSubalgebra.coe_bracket, LieHom.map_lie, LieRing.of_associative_ring_bracket]

end LieEquivSection

/-- When `L` has nondegenerate Killing form, the Lie algebra of `Aut(L)` is canonically
Lie-equivalent to `L` itself via the adjoint representation `L ≃ₗ⁅K⁆ LieDerivation K L L`. -/
def lieAutomorphismLieEquivSelf [LieAlgebra.IsKilling K L] :
    (lieAutomorphismHopfIdeal K L).lieSubalgebra (B := K) ≃ₗ⁅K⁆ L :=
  have had : Function.Bijective (LieDerivation.ad K L) :=
    ⟨LieDerivation.injective_ad_of_center_eq_bot (LieAlgebra.center_eq_bot K L),
     LieDerivation.IsKilling.exists_eq_ad⟩
  (lieAutomorphismLieEquiv K L).trans (LieEquiv.ofBijective (LieDerivation.ad K L) had).symm

/-- **The algebraic automorphism group `Aut(L)`.**
Bundled as a finite-type affine group over `K`. -/
def lieAutomorphismGroup : FiniteTypeCommHopfAlgCat.{u, u} K :=
  FiniteTypeCommHopfAlgCat.quotient
    (FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K (Module.finrank K L)))
    (lieAutomorphismHopfIdeal K L)

/-- The Lie algebra of `Aut(L)` identified with `LieDerivation K L L` via the quotient tangent
identification. -/
def lieAutomorphismGroupCotangentLieEquiv :
    Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismGroup K L)) ≃ₗ⁅K⁆
      LieDerivation K L L :=
  (Derivation.cotangentDualLieEquiv (R := K) (H := lieAutomorphismGroup K L)).trans <|
    ((lieAutomorphismHopfIdeal K L).quotientLieEquiv (B := K)).trans
      (lieAutomorphismLieEquiv K L)

section IdentityComponent

variable [IsAlgClosed K]

/-- **The identity component `Aut(L)°`.**
A connected finite-type affine algebraic group over `K`. -/
def lieAutomorphismIdentityComponent : FiniteTypeCommHopfAlgCat.{u, u} K :=
  FiniteTypeCommHopfAlgCat.identityComponent (lieAutomorphismGroup K L)

/-- The identity component `Aut(L)°` is connected. -/
instance instConnectedSpaceLieAutomorphismIdentityComponent :
    ConnectedSpace (PrimeSpectrum (lieAutomorphismIdentityComponent K L)) :=
  FiniteTypeCommHopfAlgCat.connectedSpace_identityComponent (lieAutomorphismGroup K L)

/-- The Lie algebra of `Aut(L)°` identified with `LieDerivation K L L`. -/
def lieAutomorphismIdentityComponentCotangentLieEquivDeriv :
    Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismIdentityComponent K L)) ≃ₗ⁅K⁆
      LieDerivation K L L :=
  let I := HopfAlgebra.identityComponentHopfIdeal (k := K) (H := lieAutomorphismGroup K L)
  let htop : I.lieSubalgebra (B := K) = ⊤ :=
    HopfIdeal.lieSubalgebra_identityComponentHopfIdeal_eq_top
  (Derivation.cotangentDualLieEquiv (R := K) (H := lieAutomorphismIdentityComponent K L)).trans <|
    (I.quotientLieEquiv (B := K)).trans <|
      (LieEquiv.ofEq I.lieSubalgebra ⊤ (congrArg SetLike.coe htop)).trans <|
        (LieSubalgebra.topEquiv (R := K)
          (L := Derivation K (lieAutomorphismGroup K L)
            (Bialgebra.CounitAlgebra K (lieAutomorphismGroup K L) K))).trans <|
          ((lieAutomorphismHopfIdeal K L).quotientLieEquiv (B := K)).trans
            (lieAutomorphismLieEquiv K L)

/-- **The Lie algebra of `Aut(L)°` when `L` has nondegenerate Killing form.** Over an algebraically
closed field, the cotangent dual of `Aut(L)°` is Lie-equivalent to `L`. -/
def lieAutomorphismIdentityComponentCotangentLieEquiv [LieAlgebra.IsKilling K L] :
    Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismIdentityComponent K L)) ≃ₗ⁅K⁆ L :=
  have had : Function.Bijective (LieDerivation.ad K L) :=
    ⟨LieDerivation.injective_ad_of_center_eq_bot (LieAlgebra.center_eq_bot K L),
     LieDerivation.IsKilling.exists_eq_ad⟩
  (lieAutomorphismIdentityComponentCotangentLieEquivDeriv K L).trans
    (LieEquiv.ofBijective (LieDerivation.ad K L) had).symm

/-- The Lie algebra of `Aut(L)°` has nondegenerate Killing form whenever `L` does. -/
instance instIsKillingLieAutomorphismIdentityComponentCotangent [LieAlgebra.IsKilling K L] :
    LieAlgebra.IsKilling K
      (Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismIdentityComponent K L))) :=
  (lieAutomorphismIdentityComponentCotangentLieEquiv K L).symm.isKilling

end IdentityComponent

end Definition

end

end TauCeti.GeneralLinear
