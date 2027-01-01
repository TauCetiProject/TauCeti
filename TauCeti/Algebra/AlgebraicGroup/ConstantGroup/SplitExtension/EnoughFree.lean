/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.TensorGeneration
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProductResolution

/-!
# Tensor generation for powers of extensions of a finite group by a diagonalizable group

Let `L` be a split extension of a finite group `Γ` by the diagonalizable group `D(G)` of a
commutative group `G`, over a commutative ring `R`; for example `L = D(G) ⋊ Γ`. We show that the
tensor powers of a representation `U` of `L` give enough free comodules
(`CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules`), under the conditions on `U` of
`TauCeti.ConstantGroup.IsSplitExtension.exists_isLeftResolution_tensorPowRetractHull`. That property
passes to finite products of groups and to extensions of scalars. So for every `R`-algebra `A` in
the universe of `R`, we obtain resolutions of the representations of the powers `L^I` over `A` on
finite projective modules. The terms are extensions of scalars of finite sums of exterior products
of representations of `L` over `R`. These sums are retracts of finite sums of tensor powers of a
single representation of `L^I` over `R`.

For a finite `Γ`-stable set `T` of characters let `τ` be the functional on functions on `L` which
restricts a function to `D(G)` and sums its coefficients at the characters in `T`. It acts on every
representation `M` of `L` as the projection onto the weights in `T`. This projection commutes with
`L`, because `T` is stable under `Γ`. So its image `D` on the coordinate ring of `L` is a split
finite subcoalgebra, and the comodules over `D` are the representations of `L` with weights in `T`.
A finite free `D`-comodule `F` is a quotient of a retract `E` of a sum of tensor powers of `U`, such
that the weights of `E` occur in `F`. So `E` is also a `D`-comodule, and `F` is a retract of `E`.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.containsEnoughFreeComodules_tensorPowRetractHull`: the
  criterion for the tensor powers of `U` to give enough free comodules.
* `TauCeti.ConstantGroup.IsSplitExtension.exists_containsEnoughFreeComodules_tensorPowRetractHull`:
  the existence of such a `U` on a finite projective module, if `G` is finitely generated.
* `ConstantGroup.IsSplitExtension.exists_forall_exists_isLeftResolution_sumsOfExternalTensors`:
  resolutions for the powers of `L` by finite sums of exterior products, if `G` is finitely
  generated.
* `ConstantGroup.exists_forall_exists_isLeftResolution_sumsOfExternalTensors_semidirectProduct`:
  the case of `D(G) ⋊ Γ`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11 and I.3.
-/

public section

open CategoryTheory Limits TensorProduct WithConv TauCeti.Comodule TauCeti.FGComoduleCat

universe u w

namespace TauCeti.ConstantGroup

section Generator

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {G : Type w}
  [CommGroup G] {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G}
  {s : Γ →* WithConv (C →ₐ[R] R)}
  (h : IsSplitExtension f s (.ofMulAction R Γ G))

include h

/-- **Tensor generators give enough free comodules.** Let `U` be a finitely generated representation
of `L`, such that the weights which split off `U` generate `G` as a monoid, and such that the
`Γ`-orbit of one weight vector is split off `U` freely. Then the retracts of finite sums of tensor
powers of `U` contain enough free comodules. -/
theorem IsSplitExtension.containsEnoughFreeComodules_tensorPowRetractHull
    (U : FGComoduleCat.{u, u, u} R C) {S : Set G}
    (hS : ∀ g ∈ S, HasSplitWeight R G ((corestrict f.toCoalgHom).obj U) g)
    (hS' : Submonoid.closure S = ⊤) {g₀ : G} (hg₀ : HasSplitOrbitWeight f s U g₀) :
    (tensorPowRetractHull U).ContainsEnoughFreeComodules := by
  have : Module.Free R C := h.free
  refine .of_exists_surjective fun N hN ↦ ?_
  obtain ⟨T, hT, hNT⟩ := f.toCoalgHom.exists_finset_le_range_convolutionAction_weightSum Γ hN
  let P : Module.End R C := convolutionAction (f.toCoalgHom.weightSum T)
  have hP : IsIdempotentElem P := (f.toCoalgHom.isIdempotentElem_weightSum T).map convolutionAction
  obtain ⟨D, _, _, _, i, r, hD, hD', hr, hi⟩ := hP.exists_coalgHom_comp_eq
    (h.coact_convolutionAction_weightSum hT) (f.toCoalgHom.weightSum T).coact_convolutionAction
    (h.fg_range_convolutionAction_weightSum T)
  have hPi : P ∘ₗ i.toLinearMap = i.toLinearMap := by
    rw [← hi, LinearMap.comp_assoc]
    exact LinearMap.ext fun d ↦ congrArg i (hr d)
  refine ⟨D, _, _, _, hD, hD', i, r, hr, hNT.trans ?_, fun n ↦ ?_⟩
  · exact (congrArg LinearMap.range hi).ge.trans (LinearMap.range_comp_le_range r i.toLinearMap)
  let F : FGComoduleCat.{u, u, u} R C := (corestrict i).obj (FGComoduleCat.free R D (Fin n → R))
  obtain ⟨E, -, hE, hE', p, hp⟩ := h.exists_tensorPowRetractHull_surjective U hS hS' hg₀ F
  have hF (X : FGComoduleCat.{u, u, u} R D) :
      HasWeightsIn R G ((corestrict f.toCoalgHom).obj ((corestrict i).obj X)) T :=
    (f.toCoalgHom.hasWeightsIn_corestrict_obj_iff _ T).mpr fun x ↦
      convolutionAction_eq_self_iff.mpr <| by
        -- By `corestrict_obj_coact_apply`, the coaction of `x` is the image under `X ⊗ i` of its
        -- coaction over `D`.
        have hx := congrArg (fun q ↦ q.lTensor X (coact (R := R) (C := D) (M := X) x)) hPi
        exact (LinearMap.lTensor_comp_apply _ _ _ _).symm.trans hx
  have hET := (f.toCoalgHom.hasWeightsIn_corestrict_obj_iff E T).mp <|
    hE'.mono (hasWeightsIn_iff_subset.mp (hF _))
  refine ⟨E, hE, fun e ↦ ⟨r.lTensor E (coact e), ?_⟩, p, hp⟩
  rw [← LinearMap.lTensor_comp_apply, hi, convolutionAction_eq_self_iff.mp (hET e)]

/-- If `G` is finitely generated, then there is a representation `U` of `L` on a finite projective
module, such that the retracts of finite sums of tensor powers of `U` contain enough free
comodules. -/
theorem IsSplitExtension.exists_containsEnoughFreeComodules_tensorPowRetractHull [IsMulFG G] :
    ∃ U : FGComoduleCat.{u, u, u} R C, isProjective R C U ∧
      (tensorPowRetractHull U).ContainsEnoughFreeComodules := by
  obtain ⟨U, hU, n, wt, hwt, hUwt⟩ := h.exists_isProjective_forall_hasSplitOrbitWeight
  exact ⟨U, hU, h.containsEnoughFreeComodules_tensorPowRetractHull U (S := Set.range wt)
    (Set.forall_mem_range.mpr fun i ↦ (hUwt i).hasSplitWeight_corestrict_obj) hwt (hUwt 0)⟩

/-- **Resolutions by exterior products for powers of a split extension.** Let `L` be a split
extension of a finite group `Γ` by `D(G)` with `G` finitely generated, and let `I` be a finite set.
There is a single representation `U` of `L` over `R` on a finite projective module, such that for
every `R`-algebra `A` in the universe of `R`, every representation of `L^I` over `A` on a finite
projective module has a left resolution as in
`TauCeti.FGComoduleCat.exists_isLeftResolution_sumsOfExternalTensors`. Its terms are extensions of
scalars of finite sums of exterior products of retracts of finite sums of tensor powers of `U`, and
only finitely many weights occur in it. -/
theorem IsSplitExtension.exists_forall_exists_isLeftResolution_sumsOfExternalTensors [IsMulFG G]
    (I : Type*) [Finite I] :
    letI H : CommHopfAlgCat R := .of R C
    letI L := CommHopfAlgCat.tensorPower R H I
    ∃ U : FGComoduleCat.{u, u, u} R H, isProjective R H U ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (V : FGComoduleCat.{u, u, u} A (A ⊗[R] L)),
        isProjective A _ V →
        ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] L)) ℕ) (ε : K.X 0 ⟶ V),
          FGComoduleCat.IsLeftResolution ε ∧
            (∀ n, isProjective A _ (K.X n) ∧
              (sumsOfExternalTensors fun _ : I ↦ tensorPowRetractHull U ⊓ isProjective R H).map
                (FGComoduleCat.baseChange.{u, u, u, u} R L A) (K.X n) ∧
              tensorPowRetractHull ((FGComoduleCat.baseChange.{u, u, u, u} R L A).obj
                (⨁ fun i : I ↦ (corestrict
                  (CommHopfAlgCat.includeFactor R (fun _ ↦ H) i).hom.toCoalgHom).obj U))
                (K.X n)) ∧
            ∀ {X : Type*} (f : A ⊗[R] L →ₗc[A] MonoidAlgebra A X),
              ∃ S : Finset X, ∀ n, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X n) f x = ⊥ := by
  obtain ⟨U, hU, hU'⟩ := h.exists_containsEnoughFreeComodules_tensorPowRetractHull
  exact ⟨U, hU, fun A _ _ V hV ↦
    exists_isLeftResolution_sumsOfExternalTensors (H := fun _ ↦ .of R C) (fun _ ↦ hU') A V hV⟩

end Generator

/-- **Resolutions by exterior products for `(D(G) ⋊ Γ)^I`.** Let a finite group `Γ` act on a
finitely generated commutative group `G` by automorphisms, and let `I` be a finite set. There is a
single representation `U` of the group scheme `D(G) ⋊ Γ` over `R` on a finite projective module with
the following property. For every `R`-algebra `A` in the universe of `R`, every representation `V`
of `(D(G) ⋊ Γ)^I` over `A` on a finite projective module has a left resolution `K` by
representations on finite projective modules, such that:

* Each `K.X n` is `A ⊗[R] X` for a finite sum `X` of exterior products `⊠ i, M i` over `R`, where
  the `M i` are representations of `D(G) ⋊ Γ` on finite projective modules, and retracts of finite
  sums of tensor powers of `U`.
* So each `K.X n` is a retract of a finite sum of tensor powers of `A ⊗[R] W`, where `W` is the
  direct sum over `i` of the inflations of `U` along the `i`-th projection.
* For every homomorphism from a diagonalizable group to `(D(G) ⋊ Γ)^I` over `A`, for instance the
  inclusion of `D(G)^I`, only finitely many weights occur in the resolution. -/
theorem exists_forall_exists_isLeftResolution_sumsOfExternalTensors_semidirectProduct
    (R : Type u) [CommRing R] (Γ : Type u) [Group Γ] [Finite Γ] (G : Type u) [CommGroup G]
    [IsMulFG G] [MulDistribMulAction Γ G] (I : Type*) [Finite I] :
    letI H : CommHopfAlgCat R :=
      .of R (action (DiagonalizableGroup.monoidAlgebraAut R Γ G)).coordinateHopfAlgebra
    letI L := CommHopfAlgCat.tensorPower R H I
    ∃ U : FGComoduleCat.{u, u, u} R H, isProjective R H U ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (V : FGComoduleCat.{u, u, u} A (A ⊗[R] L)),
        isProjective A _ V →
        ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] L)) ℕ) (ε : K.X 0 ⟶ V),
          FGComoduleCat.IsLeftResolution ε ∧
            (∀ n, isProjective A _ (K.X n) ∧
              (sumsOfExternalTensors fun _ : I ↦ tensorPowRetractHull U ⊓ isProjective R H).map
                (FGComoduleCat.baseChange.{u, u, u, u} R L A) (K.X n) ∧
              tensorPowRetractHull ((FGComoduleCat.baseChange.{u, u, u, u} R L A).obj
                (⨁ fun i : I ↦ (corestrict
                  (CommHopfAlgCat.includeFactor R (fun _ ↦ H) i).hom.toCoalgHom).obj U))
                (K.X n)) ∧
            ∀ {X : Type*} (f : A ⊗[R] L →ₗc[A] MonoidAlgebra A X),
              ∃ S : Finset X, ∀ n, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X n) f x = ⊥ :=
  (isSplitExtension_semidirectProduct_monoidAlgebraAut R Γ
    G).exists_forall_exists_isLeftResolution_sumsOfExternalTensors I

end TauCeti.ConstantGroup
