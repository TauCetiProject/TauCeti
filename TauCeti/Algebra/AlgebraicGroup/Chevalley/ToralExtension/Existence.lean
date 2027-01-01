/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Cover
import TauCeti.Algebra.Lie.Chevalley.Existence
import TauCeti.Algebra.Lie.Chevalley.Serre
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.AdmissibleLattice
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Representation
import TauCeti.LinearAlgebra.RootSystem.Sublattice

/-!
# Toral extensions for every irreducible root datum

A toral extension of a Chevalley datum `D` is a larger split torus that acts on the representation
of `D` (`ChevalleyDatum.ToralExtension`). This file shows that toral extensions realize every
reduced root datum with irreducible root system: every isogeny type, and every rank of the central
torus.

Let `P` be a root datum with character lattice `X`, and let `f` be a morphism from `P` to the
pinned simply connected root datum of a Dynkin type `t`. If `P` is reduced with irreducible root
system, there is such a morphism, whose map on weights sends `x` to its values on the simple coroots
(`RootPairing.Base.simplyConnectedCoverUniqueHom`).

Choose finitely many dominant characters of `P` that generate `X`, and let `V` be the direct sum of
the irreducible modules with these highest weights over the rational Chevalley Lie algebra `L` of
`P`. The orbit of the highest weight vectors under the Kostant form is a lattice in `V` with a basis
of weight vectors, whose weights `μ j` generate `X`. By the Serre presentation, the simple root
vectors of `L` and the simple coroots define a homomorphism from the pinned semisimple Lie algebra
of type `t` to `L`. Pulled back along it, `V` is a representation of the pinned Lie algebra in which
the basis vectors have the weights `f.weightMap (μ j)`. These generate a lattice that contains the
roots, so the representation is faithful, and this is the Chevalley datum `D`. The torus with
characters `X` acts on the basis vectors through the characters `μ j`, which gives the toral
extension.

If `X` is a sublattice of the weight lattice of `t` that contains the roots, there is no central
torus, and the result is that every such lattice is the weight lattice of a Chevalley datum
(`ChevalleyDatum.exists_weightLattice_eq_iff`).

## Main results

* `ChevalleyDatum.exists_toralExtension_of_hom`: a root datum with a morphism to the simply
  connected root datum of a Dynkin type is realized by a toral extension.
* `ChevalleyDatum.exists_toralExtension_of_connected`: a based root datum with irreducible root
  system is realized by a toral extension.
* `ChevalleyDatum.exists_weightLattice_eq_iff`: the weight lattices of the Chevalley data of type
  `t` are the sublattices of the weight lattice that contain the roots.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 2 and 3.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXV.
-/

open Module Set TauCeti TauCeti.UniversalEnvelopingAlgebra RootPairing
open scoped TensorProduct Matrix

namespace TauCeti.DynkinType

attribute [local instance 100] LieRing.ofAssociativeRing

variable {t : DynkinType} {ht : t.Valid}

section Pullback

variable {ι X Y V : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {c : P.ChevalleyConstants} {σ : Fin t.rank → ι}
  [AddCommGroup V] [Module ℚ V]
  (hσ : IsSerreSystem ℚ t.cartanMatrixᵀ
    (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (P.coroot (σ i)))
    (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (σ i))
    (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))))
  (ρ : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ] Module.End ℚ V)

local notation "HY" => (fun y : Y ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y)

variable (ht) in
/-- The pullback of a representation of the Chevalley Lie algebra of `P` to the pinned Lie algebra,
along the homomorphism given by the Serre system `hσ`. -/
private noncomputable def pullback :
    _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht) →ₐ[ℚ] Module.End ℚ V :=
  serreRepresentation ht rfl (ρ.comp (UniversalEnvelopingAlgebra.map ℚ (TauCeti.serreLift hσ)))

private theorem pullback_h (i : Fin t.rank) :
    pullback ht hσ ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h i)) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ
        ((1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (P.coroot (σ i)))) := by
  rw [pullback, serreRepresentation_ι_lieBasis_h, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.map_ι, TauCeti.serreLift_serreH]

private theorem pullback_rootGenerator (i : Fin t.rank ⊕ Fin t.rank) :
    pullback ht hσ ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator i)) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c
        (i.elim σ fun i ↦ P.reflectionPerm (σ i) (σ i)))) := by
  rw [pullback, serreRepresentation_ι_rootGenerator, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.map_ι]
  cases i <;> simp

/-- A vector of weight `x : X` has, under the pinned Cartan generators, the weight given by the
values of `x` on the coroots `σ i`. -/
private theorem isCartanWeightVector_pullback {x : X} {v : V}
    (hv : IsCartanWeightVector HY ρ (P.toLinearMap x) v) :
    IsCartanWeightVector (t.lieBasis ht).h (pullback ht hσ ρ) (fun i ↦ P.coroot' (σ i) x) v :=
  (isCartanWeightVector_iff _ _).mpr fun i ↦ by
    rw [pullback_h]
    exact (isCartanWeightVector_iff _ _).mp hv (P.coroot (σ i))

/-- A lattice stable under the Kostant form of `P` is stable under the pinned Kostant form. -/
private theorem pullback_mem {J : Type*} (bY : Basis J ℤ Y) (M : AddSubgroup V)
    (hM : ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm
      (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
      (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (bY j)), ∀ v ∈ M, ρ u v ∈ M) :
    ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm (t.lieBasis ht).rootGenerator (t.lieBasis ht).h,
      ∀ v ∈ M, pullback ht hσ ρ u v ∈ M := by
  refine serreRepresentation_kostantForm_mem ht rfl _ M fun u hu v hv ↦ hM _ ?_ v hv
  have hle : (serreKostantForm t.cartanMatrixᵀ).map
      (UniversalEnvelopingAlgebra.map ℚ (TauCeti.serreLift hσ)).toRingHom ≤
      UniversalEnvelopingAlgebra.kostantForm
        (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
        (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (bY j)) := by
    rw [serreKostantForm_def, map_kostantForm, UniversalEnvelopingAlgebra.kostantForm_le_iff]
    refine ⟨fun i n ↦ ?_, fun i n ↦ ?_⟩
    · cases i <;> simpa using UniversalEnvelopingAlgebra.dividedPower_mem_kostantForm _ _ _ n
    · simpa using ChevalleyLieAlgebra.ringChoose_cartan_mem_kostantForm c bY (P.coroot (σ i)) n
  exact hle (Subring.mem_map.mpr ⟨u, hu, rfl⟩)

/-- A nonzero matrix entry of a pinned simple root vector in a weight basis shifts the weight in `X`
by the corresponding root of `P`. -/
private theorem weight_eq_add {η : Type*} (M : AddSubgroup V)
    (hM : ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm
      (t.lieBasis ht).rootGenerator (t.lieBasis ht).h, ∀ v ∈ M, pullback ht hσ ρ u v ∈ M)
    (B : Basis η ℤ M) (μ : η → X)
    (hB : ∀ j, IsCartanWeightVector HY ρ (P.toLinearMap (μ j)) (B j : V))
    (i : Fin t.rank ⊕ Fin t.rank) (j k : η)
    (h : B.repr (kostantRootOperator (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
      (pullback ht hσ ρ) M hM i (B j)) k ≠ 0) :
    μ k = μ j + Sum.elim (fun i ↦ P.root (σ i)) (fun i ↦ -P.root (σ i)) i := by
  -- The operator is the first divided power of a root vector of `P`, which shifts weights.
  let x := ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c
    (i.elim σ fun i ↦ P.reflectionPerm (σ i) (σ i))))
  have hM' (v) (hv : v ∈ M) : Associative.dividedPower 1 x • v ∈ M := by
    simpa only [pullback_rootGenerator, Module.End.smul_def] using
      dividedPower_apply_mem_of_kostantForm_apply_mem _ _ _ hM i 1 hv
  have hop : integralDividedPower x M 1 hM' (B j) =
      kostantRootOperator (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        (pullback ht hσ ρ) M hM i (B j) := Subtype.ext <| by
    rw [coe_integralDividedPower_one_apply, coe_kostantRootOperator_apply, pullback_rootGenerator,
      Module.End.smul_def]
  rw [← hop] at h
  have hk := weight_eq_add_of_repr_integralDividedPower_ne_zero
    (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) HY ρ M B
    (fun j ↦ ⇑(P.toLinearMap (μ j))) hB (α := ⇑(P.toLinearMap (P.root _)))
    (fun y ↦ ChevalleyLieAlgebra.tmul_cartan_lie_tmul_root c y _) 1 hM' h
  have hk' : P.toLinearMap (μ k) =
      P.toLinearMap (μ j + P.root (i.elim σ fun i ↦ P.reflectionPerm (σ i) (σ i))) := by
    rw [map_add]
    exact DFunLike.coe_injective (by simpa using hk)
  rw [P.toLinearMap.toPerfPair.injective hk']
  cases i <;> simp

end Pullback

section Hom

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (f : P.Hom (t.simplyConnectedRootDatum ht))

/-- The root of `P` that corresponds to the `i`-th simple root of the pinned root datum. -/
private noncomputable def simplePreimage (i : Fin t.rank) : ι :=
  f.indexEquiv.symm (t.simpleIndex ht i)

/-- The root vectors of `P` for the simple roots satisfy the Serre relations of type `t`. -/
private theorem isSerreSystem_simplePreimage (c : P.ChevalleyConstants) :
    IsSerreSystem ℚ t.cartanMatrixᵀ
      (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (P.coroot (simplePreimage f i)))
      (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (simplePreimage f i))
      (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c
        (P.reflectionPerm (simplePreimage f i) (simplePreimage f i))) := by
  have he (i j) : P.pairing (f.indexEquiv.symm i) (f.indexEquiv.symm j) =
      (t.simplyConnectedRootDatum ht).pairing i j := by
    simpa using (f.pairing (i := f.indexEquiv.symm i) (j := f.indexEquiv.symm j)).symm
  let b : P.Base := (t.simplyConnectedBase ht).mapOfPairingIn f.indexEquiv.symm
    (pairingIn_eq_of_pairing_eq he)
  let s (i : Fin t.rank) : b.support := ⟨simplePreimage f i, by simp [b, simplePreimage]⟩
  have hs : Function.Injective s := fun i j h ↦ by simpa [s, simplePreimage] using h
  have hA : b.cartanMatrixᵀ.submatrix s s = t.cartanMatrixᵀ := by
    ext i j
    simp [Base.cartanMatrix, Base.cartanMatrixIn_def, s, he, simplePreimage]
  simpa [hA, Function.comp_def, s] using (b.isSerreSystem_tmul_root c ℚ).submatrix hs

/-- A root of `P` is the combination of the simple roots with the pinned coefficients. -/
private theorem sum_simpleRootCoefficients_smul_root_simplePreimage (i : ι) :
    ∑ k, t.simpleRootCoefficients ht (f.indexEquiv i) k • P.root (simplePreimage f k) =
      P.root i := by
  have h := (sum_zsmul_root_eq_zero_iff_of_pairingIn (P := P)
    (P₂ := t.simplyConnectedRootDatum ht) f.indexEquiv
    (pairingIn_eq_of_pairing_eq fun _ _ ↦ f.pairing)
    (Option.elim · (-1) (t.simpleRootCoefficients ht (f.indexEquiv i)))
    (Option.elim · i (simplePreimage f))).mp (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_one_smul,
        simplePreimage, Equiv.apply_symm_apply]
      rw [t.sum_smul_root_simpleIndex ht, t.vecMul_simpleRootCoefficients ht, neg_add_cancel])
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_one_smul] at h
  exact (neg_add_eq_zero.mp h).symm

omit [Finite ι] in
/-- The coordinates of `f.weightMap x` are the values of `x` on the simple coroots. -/
private theorem weightMap_apply_eq_coroot' (x : X) (k : Fin t.rank) :
    f.weightMap x k = P.coroot' (simplePreimage f k) x := by
  rw [← f.coroot'_weightMap, simplePreimage, Equiv.apply_symm_apply, t.coroot'_simpleIndex_apply ht]

omit [Finite ι] in
/-- The roots of the pinned root datum are images of roots of `P`. -/
private theorem rootSpan_le_range_weightMap :
    (t.simplyConnectedRootDatum ht).rootSpan ℤ ≤ LinearMap.range f.weightMap := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
  exact ⟨P.root i, RootPairing.Hom.root_weightMap_apply _ _ i f⟩

end Hom

/-- A sublattice of the weight lattice of type `t` that contains the roots has full rank. -/
private theorem finrank_eq_rank_of_rootSpan_le {Λ : Submodule ℤ (Fin t.rank → ℤ)}
    (h : (t.simplyConnectedRootDatum ht).rootSpan ℤ ≤ Λ) : finrank ℤ Λ = t.rank := by
  have h1 : finrank ℤ ((t.simplyConnectedRootDatum ht).rootSpan ℤ) = t.rank := by
    rw [finrank_eq_card_basis ((t.simplyConnectedBase ht).toWeightBasisInt.reindex
      (t.simpleSupportEquivSimplyConnectedBase ht).symm), Fintype.card_fin]
  have h2 := Submodule.finrank_mono h
  have h3 := Submodule.finrank_le Λ
  rw [finrank_fin_fun] at h3
  omega

public section

namespace ChevalleyDatum

/-- The toral extension defined by a representation `ρ` of the rational Chevalley Lie algebra of
`P`, a lattice `M` stable under the Kostant form, and a basis of `M` by weight vectors whose
weights `μ j` generate `X`. -/
private theorem exists_of_weightBasis {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (f : P.Hom (t.simplyConnectedRootDatum ht))
    (c : P.ChevalleyConstants) {J : Type*} (bY : Basis J ℤ Y)
    {κ : Type} [Finite κ] (bX : Basis κ ℤ X)
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ]
      Module.End ℚ V) (M : AddSubgroup V)
    (hM : ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm
      (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
      (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (bY j)), ∀ v ∈ M, ρ u v ∈ M)
    (hspan : Submodule.span ℚ (M : Set V) = ⊤) {n : ℕ} (B : Basis (Fin n) ℤ M) (μ : Fin n → X)
    (hB : ∀ j, IsCartanWeightVector (fun y : Y ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y) ρ
      (P.toLinearMap (μ j)) (B j : V))
    (hμ : Submodule.span ℤ (range μ) = ⊤) :
    ∃ (D : ChevalleyDatum t ht) (E : D.ToralExtension κ),
      (∀ i, E.root (f.indexEquiv i) = bX.equivFun (P.root i)) ∧
      ∀ x, ∑ k, E.restrict (bX.equivFun x) k • (D.weightLatticeBasis k : Fin t.rank → ℤ) =
        f.weightMap x := by
  have hσ := isSerreSystem_simplePreimage f c
  have hwt (j) : IsCartanWeightVector (t.lieBasis ht).h (pullback ht hσ ρ) (f.weightMap (μ j))
      (B j : V) := by
    convert isCartanWeightVector_pullback hσ ρ (hB j) using 1
    ext k
    exact weightMap_apply_eq_coroot' f _ k
  have hrange : Submodule.span ℤ (range fun j ↦ f.weightMap (μ j)) =
      LinearMap.range f.weightMap := by
    rw [range_comp' f.weightMap μ, ← Submodule.map_span, hμ, Submodule.map_top]
  have hroot : (t.simplyConnectedRootDatum ht).rootSpan ℤ ≤
      Submodule.span ℤ (range fun j ↦ f.weightMap (μ j)) :=
    hrange ▸ rootSpan_le_range_weightMap f
  let D : ChevalleyDatum t ht :=
    { carrier := V
      representation := pullback ht hσ ρ
      injective_representation_ι := representation_ι_injective_of_rootSpan_le ht _ hwt
        (fun j ↦ by simpa using B.ne_zero j) hroot
      lattice := M
      representation_mem_lattice := pullback_mem hσ ρ bY M hM
      span_lattice_eq_top := hspan
      dim := n
      basis := B
      weight := fun j ↦ f.weightMap (μ j)
      isCartanWeightVector_basis := hwt
      weightLatticeBasis := finBasisOfFinrankEq ℤ _ (finrank_eq_rank_of_rootSpan_le hroot) }
  let r : X →ₗ[ℤ] D.weightLattice := f.weightMap.codRestrict _ fun x ↦
    hrange.ge (LinearMap.mem_range_self _ x)
  have hr (x : X) : D.weightLatticeBasis.equivFun (r (bX.equivFun.symm (bX.equivFun x))) =
      D.weightLatticeBasis.equivFun (r x) := by rw [LinearEquiv.symm_apply_apply]
  let E : D.ToralExtension κ :=
    { weight := fun j ↦ bX.equivFun (μ j)
      simpleRoot := fun i ↦ bX.equivFun (P.root (simplePreimage f i))
      weight_eq_add_of_repr_ne_zero := fun i j k h ↦ by
        rw [weight_eq_add hσ ρ M _ B μ hB i j k h, map_add]
        cases i <;> simp
      restrict := D.weightLatticeBasis.equivFun.toLinearMap ∘ₗ r ∘ₗ bX.equivFun.symm.toLinearMap
      restrict_weight := fun j ↦ (hr (μ j)).trans (D.coordinateWeight_def j).symm
      span_range_weight_eq_top := by
        rw [range_comp' bX.equivFun μ, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, hμ,
          Submodule.map_top, LinearEquiv.range] }
  refine ⟨D, E, fun i ↦ ?_, fun x ↦ ?_⟩
  · rw [E.root_def, ← sum_simpleRootCoefficients_smul_root_simplePreimage f i, map_sum]
    simp only [map_zsmul, E]
  · have h := congrArg Subtype.val (D.weightLatticeBasis.sum_equivFun (r x))
    rw [← hr, Submodule.coe_sum] at h
    exact h.trans (LinearMap.codRestrict_apply _ _ _)

/-- The weight lattice of a Chevalley datum whose toral extension realizes `g` as the restriction of
characters is the image of `g`. -/
private theorem weightLattice_eq_range {X : Type*} [AddCommGroup X] {κ : Type} [Finite κ]
    {D : ChevalleyDatum t ht} (E : D.ToralExtension κ) (bX : Basis κ ℤ X)
    {g : X →ₗ[ℤ] Fin t.rank → ℤ}
    (hE : ∀ x, ∑ k, E.restrict (bX.equivFun x) k • (D.weightLatticeBasis k : Fin t.rank → ℤ) =
      g x) : D.weightLattice = LinearMap.range g := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨y, hy⟩ := E.restrict_surjective (D.weightLatticeBasis.equivFun ⟨x, hx⟩)
    obtain ⟨z, rfl⟩ := bX.equivFun.surjective y
    have h := congrArg Subtype.val (D.weightLatticeBasis.sum_equivFun ⟨x, hx⟩)
    rw [← hy, Submodule.coe_sum] at h
    exact ⟨z, (hE z).symm.trans h⟩
  · rintro _ ⟨x, rfl⟩
    rw [← hE]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (D.weightLatticeBasis k).property

/-- **Existence of toral extensions.** Let `P` be a root datum with finitely many roots and `f` a
morphism from `P` to the simply connected root datum of a Dynkin type `t`, and let `bX` be a basis
of the character lattice `X` of `P`. Then there are a Chevalley datum `D` of type `t` and a toral
extension `E` of `D` such that, in the coordinates of `bX`, the torus of `E` has the characters `X`,
the roots of `E` are the roots of `P`, and the restriction of characters to the torus of `D`, viewed
in the weight lattice of `D`, is the map `f.weightMap`. The last condition determines the
coroots of `P`, because the coordinates of `f.weightMap x` are the values of `x` on the simple
coroots. -/
theorem exists_toralExtension_of_hom {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (f : P.Hom (t.simplyConnectedRootDatum ht))
    {κ : Type} [Finite κ] (bX : Basis κ ℤ X) :
    ∃ (D : ChevalleyDatum t ht) (E : D.ToralExtension κ),
      (∀ i, E.root (f.indexEquiv i) = bX.equivFun (P.root i)) ∧
      ∀ x, ∑ k, E.restrict (bX.equivFun x) k • (D.weightLatticeBasis k : Fin t.rank → ℤ) =
        f.weightMap x := by
  have : Finite ι := .of_equiv _ f.indexEquiv.symm
  -- The carrier of a Chevalley datum lives in `Type`, so first replace `P` by an equivalent root
  -- datum on `κ → ℤ` and its dual.
  let e := P.equivMapDual f.indexEquiv bX.equivFun
  let f' := f.comp e.symm.toHom
  have := t.isReduced_simplyConnectedRootDatum ht
  have := f'.isReduced_source
  obtain ⟨b⟩ := (P.mapDual f.indexEquiv bX.equivFun).nonempty_base_int
  let c := b.chevalleyConstants
  let bY := Free.chooseBasis ℤ (Dual ℤ (κ → ℤ))
  -- The characters `μ` of this weight basis generate the character lattice.
  obtain ⟨s, -, -, n, B, μ, hB, hμ⟩ := b.exists_highestWeightLattice_span_weights_eq_top c bY
  obtain ⟨D, E, h1, h2⟩ := exists_of_weightBasis f' c bY (Pi.basisFun ℤ κ) _
    (b.highestWeightLattice c bY s).toAddSubgroup
    (fun u hu v hv ↦ b.representation_mem_highestWeightLattice c bY s hu hv)
    (b.span_highestWeightLattice_eq_top c bY s) B μ hB hμ
  refine ⟨D, E, fun i ↦ ?_, fun x ↦ ?_⟩
  · simpa [f', e] using h1 (f.indexEquiv i)
  · have h := h2 (bX.equivFun x)
    have he : e.symm.weightMap (bX.equivFun x) = x := by
      simpa [e] using e.weightEquiv_symm_weightMap x
    rwa [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Hom.comp_weightMap_apply, he] at h

/-- **Every irreducible based root datum is realized by a toral extension.** Let `P` be a root datum
with finitely many roots, a base `b`, and connected non-orthogonality graph, which says that the
root system is irreducible, and let `bX` be a basis of its character lattice `X`. Then there are a
Dynkin type `t`, a Chevalley datum `D` of type `t`, and a toral extension `E` of `D` whose torus
has the characters `X` in the coordinates of `bX`, such that

* the numbering `e` of the simple roots matches the Cartan matrices,
* the numbering `g` of the roots extends `e`, and the roots of `E` are the roots of `P`, and
* the restriction of a character `x` to the torus of `D`, viewed in the weight lattice of `D`, has
  as coordinates the values of `x` on the simple coroots of `P`.

There is no hypothesis on the centre: the coroots need not span the cocharacters, nor the roots the
characters. -/
theorem exists_toralExtension_of_connected {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (b : P.Base) (h : P.nonorthogonalGraph.Connected)
    {κ : Type} [Finite κ] (bX : Basis κ ℤ X) :
    ∃ (t : DynkinType) (ht : t.Valid) (e : Fin t.rank ≃ b.support) (g : ι ≃ Fin t.numRoots)
      (D : ChevalleyDatum t ht) (E : D.ToralExtension κ),
      (∀ k l, b.cartanMatrix (e k) (e l) = t.cartanMatrix k l) ∧
      (∀ k, g (e k) = t.simpleIndex ht k) ∧
      (∀ i, E.root (g i) = bX.equivFun (P.root i)) ∧
      ∀ x, ∑ k, E.restrict (bX.equivFun x) k • (D.weightLatticeBasis k : Fin t.rank → ℤ) =
        fun k ↦ P.coroot' (e k) x := by
  have := b.isReduced
  have : Module.Finite ℤ X := .of_basis bX
  have : Module.Finite ℤ Y := .equiv P.flip.toLinearMap.toPerfPair.symm
  have := h.preconnected.subsingleton_connectedComponent
  let _ : Unique P.Component := uniqueOfSubsingleton (P.componentOf h.nonempty.some)
  let f := b.simplyConnectedCoverUniqueHom
  obtain ⟨D, E, h1, h2⟩ := exists_toralExtension_of_hom f bX
  refine ⟨_, _, (b.componentSupportEquiv default).symm.trans
    (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _), f.indexEquiv, D, E, fun k l ↦ ?_,
    fun k ↦ ?_, h1, fun x ↦ (h2 x).trans ?_⟩
  · simpa using (b.cartanMatrix_componentSupportEquiv default
      ((b.componentSupportEquiv default).symm k) ((b.componentSupportEquiv default).symm l)).symm
  · exact b.simplyConnectedCoverUniqueHom_indexEquiv_componentSupportEquiv_symm k
  · exact funext fun k ↦ b.simplyConnectedCoverUniqueHom_weightMap_apply x k

/-- **Every isogeny type is realized**: a sublattice of the weight lattice of type `t` is the weight
lattice of a Chevalley datum of type `t` if and only if it contains the roots. -/
theorem exists_weightLattice_eq_iff {Λ : Submodule ℤ (Fin t.rank → ℤ)} :
    (∃ D : ChevalleyDatum t ht, D.weightLattice = Λ) ↔
      (t.simplyConnectedRootDatum ht).rootSpan ℤ ≤ Λ := by
  refine ⟨fun ⟨_, hD⟩ ↦ hD ▸ rootSpan_le_weightLattice _, fun h ↦ ?_⟩
  have : HasUniqueDiv Λ := Function.Injective.hasUniqueDiv Λ.subtype.toAddMonoidHom
    Λ.injective_subtype
  let f := (t.simplyConnectedRootDatum ht).comapWeightHom Λ.subtype Λ.injective_subtype
    (fun i ↦ ⟨_, h (Submodule.subset_span (mem_range_self i))⟩) fun _ ↦ rfl
  let bX : Basis (Fin t.rank) ℤ Λ := finBasisOfFinrankEq ℤ _ (finrank_eq_rank_of_rootSpan_le h)
  obtain ⟨D, E, -, hE⟩ := exists_toralExtension_of_hom f bX
  refine ⟨D, (weightLattice_eq_range E bX hE).trans ?_⟩
  exact (congrArg LinearMap.range (comapWeightHom_weightMap ..)).trans Λ.range_subtype

end ChevalleyDatum

end

end TauCeti.DynkinType
