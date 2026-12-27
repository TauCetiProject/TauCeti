/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Isomonodromy
import TauCeti.Algebra.AlgebraicGroup.Smooth.Points
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Exponential
import TauCeti.Algebra.Lie.Graded.BaseChange
import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule
import TauCeti.RingTheory.HahnSeries.Ker
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Formal smoothness of opers and of their isomonodromy groupoid

Let `G = Spec H` be an affine group scheme over a field `k` of characteristic zero, with a
homomorphism `T → G` from the split torus of a root datum with a base and with finite-dimensional
cotangent space at the identity, and let `φ : B → C` be a surjection of differential `k`-algebras
with nilpotent kernel. This file lifts opers and isomorphisms between their connections from `C` to
`B`. All results except the lifting of opers assume that `f = ∑ᵢ fᵢ` belongs to an `sl₂`-triple
whose neutral element is the differential of `2ρ^∨`, as for the principal `sl₂`-triple of a split
reductive group. The lifting of gauge transformations also assumes that `G` is smooth.

* Opers lift (`Derivation.IsOper.exists_mapValue_eq`). An oper is `∑ᵢ ψᵢ fᵢ + v` with `ψᵢ` units and
  `v ∈ 𝔟 ⊗ C`, and units and elements of `𝔟 ⊗ C` lift. This only uses that `φ` is surjective and
  reflects units.
* Assume the `sl₂`-triple, that `G` is smooth, and that `φ` commutes with the derivations and has
  nilpotent kernel. Let `D + A` be any connection over `B`, and let `g ∈ G(C)` take its base change
  to an oper. Then `g` lifts to `g' ∈ G(B)` taking `D + A` itself to an oper
  (`IsSl2Triple.exists_mapValue_eq_and_isOper_pointGauge`). This is the infinitesimal lifting
  property of the map from opers to connections modulo gauge transformations.

For the second statement, first lift `g` to `G(B)` by smoothness of `G`. The transformed connection
is then an oper modulo the kernel of `φ`, and it is corrected by a point of `G(B)` that is trivial
modulo the kernel, by successive approximation
(`Derivation.exists_mem_congruenceSubgroup_pointGauge_sub_mem_baseChange_layer_zero`). The
correction exists because `f` is assumed to belong to an `sl₂`-triple, so that `𝔤 = 𝔟 + [f, 𝔤]`
compatibly with the grading by `2ρ^∨`. The same holds over `B` with `∑ᵢ ψᵢ fᵢ` in place of `f`, for
all units `ψᵢ` of `B`: multiply each weight space of the torus by a unit that depends only on the
weight, chosen so that the bracket with `f` becomes the bracket with `∑ᵢ ψᵢ fᵢ`. This does not need
a point of the torus with `αᵢ(t) = ψᵢ`, which need not exist, for instance for `SL₂`, where
`α(t) = t²`.

On the punctured disc this is the trivial-torsor version, before opers are identified along oper
isomorphisms, of the statement that the source map `Isom_Op → Op(D^×)` is formally smooth. This map
sends a pair of opers with an isomorphism of their connections to the first oper. Its infinitesimal
lifting property, for opers on the trivial torsor, is that base change of the isomonodromy
groupoids along a surjection `S' → S` with nilpotent kernel is an isofibration, again under the
assumptions on `f` and `G`
(`TauCeti.HopfAlgebra.isIsofibration_operIsomonodromyGroupoidFunctor_map`). Isofibrations lift
isomorphisms with either endpoint prescribed, so this is also the statement for the target map.
Formal smoothness of the maps to `Op(D^×)` itself, where opers are identified along oper
isomorphisms, is not proved here.

## Main results

The results named `IsSl2Triple` and the last one assume the `sl₂`-triple.

* `Derivation.HasOperSymbol.exists_mapValue_eq`, `Derivation.IsOper.exists_mapValue_eq`: opers lift
  along surjections that reflect units, and connections with an oper symbol lift with prescribed
  symbol along all surjections.
* `IsSl2Triple.exists_mem_layer_add_lie_mem_of_isOper`,
  `IsSl2Triple.mem_layer_add_one_of_lie_mem_of_isOper`: transversality of opers, and injectivity of
  the bracket with an oper on positive weights.
* `IsSl2Triple.exists_mapValue_eq_one_and_isOper_pointGauge`: a connection that is an oper modulo a
  nilpotent differential ideal becomes one after a gauge transformation trivial modulo that ideal.
* `IsSl2Triple.exists_mapValue_eq_and_isOper_pointGauge`: gauge transformations to opers lift when
  `G` is smooth.
* `TauCeti.HopfAlgebra.operFunctor_map_surjective`: opers on the trivial torsor over the punctured
  disc lift along surjections with nilpotent kernel.
* `TauCeti.HopfAlgebra.isIsofibration_operIsomonodromyGroupoidFunctor_map`: when `G` is smooth, so
  do isomorphisms of their connections, with either endpoint prescribed.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.1–§4.2; the lifting
  property is Proposition 4.1.1.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2, for the principal grading and the transversality of `f`.
-/

public section

open TauCeti RootPairing WithConv TensorProduct

universe u v w x

namespace Derivation

section Lift

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {B C : Type*} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
  {φ : B →ₐ[R] C}

/-- **Connections with an oper symbol lift** along a surjection `φ` of coefficient algebras, and the
symbol of the lift can be any lift `ψ` of the given symbol. -/
theorem HasOperSymbol.exists_mapValue_eq (hφ : Function.Surjective φ)
    {A : Derivation R H (Bialgebra.CounitAlgebra R H C)} {ψ : b.support → B}
    (h : HasOperSymbol e A (φ ∘ ψ)) :
    ∃ A' : Derivation R H (Bialgebra.CounitAlgebra R H B),
      Derivation.mapValue φ A' = A ∧ HasOperSymbol e A' ψ := by
  obtain ⟨v, hv, rfl⟩ := (hasOperSymbol_iff_exists_add e).1 h
  obtain ⟨y, rfl⟩ := (tangentScalarExtensionEquiv (R := R) (A := H) (B := C)).surjective v
  rw [BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff] at hv
  obtain ⟨x, hx, rfl⟩ := Submodule.exists_mem_baseChange_rTensor_eq hφ hv
  refine ⟨negSimpleTangent e ψ + tangentScalarExtensionEquiv x, ?_, ?_⟩
  · rw [map_add, mapValue_negSimpleTangent, mapValue_tangentScalarExtensionEquiv]
  · rwa [hasOperSymbol_negSimpleTangent_add_iff,
      BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff]

/-- **Opers lift** along a surjection of coefficient algebras that reflects units, for instance one
whose kernel consists of nilpotent elements (`RingHom.isLocalHom_of_surjective_of_isNilpotent_ker`).
-/
theorem IsOper.exists_mapValue_eq [IsLocalHom (φ : B →+* C)] (hφ : Function.Surjective φ)
    {A : Derivation R H (Bialgebra.CounitAlgebra R H C)} (h : IsOper e A) :
    ∃ A' : Derivation R H (Bialgebra.CounitAlgebra R H B),
      Derivation.mapValue φ A' = A ∧ IsOper e A' := by
  obtain ⟨ψ, hψ⟩ := (isOper_iff e).1 h
  choose ψ' hψ' using fun i ↦ hφ (ψ i)
  obtain ⟨A', hA', hs⟩ := HasOperSymbol.exists_mapValue_eq (e := e) (A := A) (ψ := ψ') hφ (by
    simpa [Function.comp_def, hψ'] using hψ)
  refine ⟨A', hA', hs.isOper_iff.2 fun i ↦ isUnit_of_map_unit (φ : B →+* C) _ ?_⟩
  simp [hψ']

attribute [local instance] adjointComodule in
/-- **The bracket with an oper is conjugate to the bracket with `∑ᵢ fᵢ` up to higher weight.** Let
`F` be the weight filtration of `𝔤` for `2ρ^∨`, and let `D + A` be an oper over `B`. Some `B`-linear
automorphism `σ` of `B ⊗ 𝔤` preserves the layers of `F` and carries the bracket with `∑ᵢ fᵢ`, which
lowers weights by `2`, to the bracket with `A`, up to terms that do not lower weights. -/
private theorem exists_linearEquiv_lie_symm_sub_mem_layer
    {F : LieFiltration ℤ R (Module.Dual R (Bialgebra.CotangentSpace R H))}
    (hF : ∀ n, F.layer n = (π.cocharacter (P.twoWeylCocharacter b)).weightFiltration
      (Module.Dual R (Bialgebra.CotangentSpace R H)) n)
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} (hA : IsOper e A) :
    ∃ σ : (B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) ≃ₗ[B]
        B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H),
      (∀ n x, σ x ∈ (F.layer n).baseChange B ↔ x ∈ (F.layer n).baseChange B) ∧
      ∀ n, ∀ x ∈ (F.layer n).baseChange B,
        ⁅σ x, tangentScalarExtensionEquiv.symm A⁆ - σ ⁅x, (1 : B) ⊗ₜ[R]
          ∑ j, (e j 1 : Module.Dual R (Bialgebra.CotangentSpace R H))⁆ ∈
            (F.layer n).baseChange B := by
  classical
  -- The layers of `F` are sums of weight spaces of the torus.
  have hF' (n : ℤ) : F.layer n =
      ⨆ μ ∈ {μ | n ≤ DiagonalizableGroup.pairing μ (P.twoWeylCocharacter b)},
        adjointWeightSpace π μ := by
    rw [hF, BialgHom.weightFiltration_cocharacter]
    simp only [adjointWeightSpace_eq_weightSpace, Set.mem_ofPred_eq]
  obtain ⟨ψ, hψ⟩ := (isOper_iff e).1 hA
  have hroot : LinearIndependent ℤ fun j : b.support ↦ P.root j :=
    b.linearIndepOn_root.restrict_scalars' ℤ
  obtain ⟨s, hs⟩ := hroot.neg.exists_forall_add_eq_mul ψ
  -- Rescaling the weight spaces carries `∑ᵢ fᵢ` to `∑ᵢ ψᵢ fᵢ`.
  obtain ⟨σ, hσ, hlie⟩ := exists_linearEquiv_lie_sum_tmul
    (isInternal_adjointWeightSpace π) (ψ := fun j ↦ (ψ j : B)) (s := fun μ ↦ s μ.toAdd)
    (τ := fun (j : b.support) μ ↦ μ * Multiplicative.ofAdd (-(P.root j)))
    (fun j μ y hy ↦ lie_mem_adjointWeightSpace_mul hy (e j 1).property)
    (fun j μ ↦ by simpa using congrArg Units.val (hs μ.toAdd j))
  have hσF (n x) : σ x ∈ (F.layer n).baseChange B ↔ x ∈ (F.layer n).baseChange B := by
    rw [hF', hσ]
  refine ⟨σ, hσF, fun n x hx ↦ ?_⟩
  -- The part of `A` in `𝔟 ⊗ B` has nonnegative weight.
  have hv : tangentScalarExtensionEquiv.symm A -
      ∑ j, (ψ j : B) ⊗ₜ[R] (e j 1 : Module.Dual R (Bialgebra.CotangentSpace R H)) ∈
        (F.layer 0).baseChange B := by
    rw [hF, ← BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff,
      map_sub, LinearEquiv.apply_symm_apply, ← negSimpleTangent_apply]
    exact (hasOperSymbol_iff e).1 hψ
  rw [← hσF, ← F.baseChange_layer B] at hx
  rw [← F.baseChange_layer B] at hv ⊢
  simpa only [hlie, lie_sub, add_zero] using (F.baseChange B).lie_mem hx hv

end Lift

section Congruence

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {B C : Type*} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  {φ : B →ₐ[k] C} {D : Derivation k B B} {E : Derivation k C C}

variable {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
include t

/-- **Transversality of opers.** Let `f = ∑ᵢ fᵢ` belong to an `sl₂`-triple whose neutral element is
the differential `h` of `2ρ^∨`, and let `D + A` be an oper over `B`. For `i < 0`, every `x` of
weight at least `i` in `B ⊗ 𝔤`, for the grading by `ad h`, is moved into weights at least `i + 1` by
adding `⁅y, A⁆` for some `y` of weight at least `i + 2`. -/
theorem _root_.IsSl2Triple.exists_mem_layer_add_lie_mem_of_isOper
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)} (hA : IsOper e A) {i : ℤ} (hi : i < 0)
    {x : B ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd k ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer
          i).baseChange B) :
    ∃ y ∈ ((LieFiltration.ofEigenspaceAd k ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer
          (i + 2)).baseChange B,
      x + ⁅y, tangentScalarExtensionEquiv.symm A⁆ ∈
        ((LieFiltration.ofEigenspaceAd k ((cotangentDualLieEquiv (R := k) (H := H)).symm
          (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
            ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer
              (i + 1)).baseChange B := by
  obtain ⟨σ, hσ, hlie⟩ := exists_linearEquiv_lie_symm_sub_mem_layer
    (fun n ↦ (BialgHom.weightFiltration_dual_cotangentSpace_eq_ofEigenspaceAd_layer _ n).symm) hA
  obtain ⟨x, rfl⟩ := σ.surjective x
  obtain ⟨y, hy, hxy⟩ := Submodule.exists_mem_baseChange_add_lie_mem
    (fun _ ↦ t.exists_mem_layer_add_lie_mem_ker_ad_e) ((hσ _ _).1 hx)
  refine ⟨σ y, (hσ _ _).2 hy, ?_⟩
  have h := add_mem ((hσ (i + 1) _).2 (Submodule.baseChange_mono B
      (t.ker_ad_e_le_layer_zero.trans (LieFiltration.antitone _ (by omega : i + 1 ≤ 0))) hxy))
    (Submodule.baseChange_mono B (LieFiltration.antitone _ (by omega : i + 1 ≤ i + 2))
      (hlie _ _ hy))
  rwa [map_add, add_assoc, add_sub_cancel] at h

/-- **Injectivity of the bracket with an oper on positive weights.** Let `f = ∑ᵢ fᵢ` belong to an
`sl₂`-triple whose neutral element is the differential `h` of `2ρ^∨`, and let `D + A` be an oper
over `B`. If `x ∈ B ⊗ 𝔤` has weight at least `i > 0`, for the grading by `ad h`, and `⁅x, A⁆` has
weight at least `i - 1`, then `x` has weight at least `i + 1`. -/
theorem _root_.IsSl2Triple.mem_layer_add_one_of_lie_mem_of_isOper
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)} (hA : IsOper e A) {i : ℤ} (hi : 0 < i)
    {x : B ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd k ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer
          i).baseChange B)
    (hxA : ⁅x, tangentScalarExtensionEquiv.symm A⁆ ∈
      ((LieFiltration.ofEigenspaceAd k ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer
          (i - 1)).baseChange B) :
    x ∈ ((LieFiltration.ofEigenspaceAd k ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer
          (i + 1)).baseChange B := by
  obtain ⟨σ, hσ, hlie⟩ := exists_linearEquiv_lie_symm_sub_mem_layer
    (fun n ↦ (BialgHom.weightFiltration_dual_cotangentSpace_eq_ofEigenspaceAd_layer _ n).symm) hA
  obtain ⟨x, rfl⟩ := σ.surjective x
  rw [hσ] at hx ⊢
  have h := sub_mem hxA (Submodule.baseChange_mono B
    (LieFiltration.antitone _ (by omega : i - 1 ≤ i)) (hlie _ _ hx))
  rw [sub_sub_cancel, hσ] at h
  convert t.mem_baseChange_layer_add_two_of_lie_mem
    (Submodule.baseChange_mono B (LieFiltration.antitone _ (by omega : 1 ≤ i)) hx) h using 3
  omega

/-- **Correction to an oper.** Let `f = ∑ᵢ fᵢ` belong to an `sl₂`-triple whose neutral element is
the differential of `2ρ^∨`, and let `φ : B → C` be a surjection with nilpotent kernel stable under
`D`. A connection `D + A` over `B` whose image over `C` is an oper becomes an oper after a gauge
transformation by some `g ∈ G(B)` with trivial image in `G(C)`. -/
theorem _root_.IsSl2Triple.exists_mapValue_eq_one_and_isOper_pointGauge
    (hφ : Function.Surjective φ) (hker : IsNilpotent (RingHom.ker (φ : B →+* C)))
    (hD : ∀ x, φ x = 0 → φ (D x) = 0) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : IsOper e (Derivation.mapValue φ A)) :
    ∃ g : WithConv (H →ₐ[k] B), AlgHom.mapValue φ g = 1 ∧ IsOper e (D.pointGauge g A) := by
  have := (φ : B →+* C).isLocalHom_of_surjective_of_isNilpotent_ker' hφ hker
  obtain ⟨A₀, hA₀, h₀⟩ := hA.exists_mapValue_eq hφ
  obtain ⟨M, -, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := k)
  have hAA₀ : A - A₀ ∈ Bialgebra.congruenceTangent k H (RingHom.ker (φ : B →+* C)) :=
    Bialgebra.mem_congruenceTangent_iff.2 fun h ↦ by
      rw [RingHom.mem_ker, RingHom.coe_coe, ← Bialgebra.CounitAlgebra.algEquivSelf_map,
        ← mapValue_apply, map_sub, hA₀, sub_self, zero_apply, map_zero]
  obtain ⟨g, hg, hgA⟩ := exists_mem_congruenceSubgroup_pointGauge_sub_mem_baseChange_layer_zero hM D
    hker hD (fun i hi x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := t.exists_mem_layer_add_lie_mem_of_isOper h₀ hi hx
      exact ⟨y, Submodule.baseChange_mono B (LieFiltration.antitone _ (by omega)) hy, hxy⟩) hAA₀
  rw [← HopfAlgebra.ker_mapValue_eq_congruenceSubgroup, MonoidHom.mem_ker] at hg
  refine ⟨g, hg, ?_⟩
  obtain ⟨ψ, hψ⟩ := (isOper_iff e).1 h₀
  refine (isOper_iff e).2 ⟨ψ, ?_⟩
  rw [← BialgHom.weightFiltration_dual_cotangentSpace_eq_ofEigenspaceAd_layer,
    ← BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff,
    LinearEquiv.apply_symm_apply] at hgA
  simpa using hψ.add_of_mem hgA

/-- **The infinitesimal lifting property of opers over connections modulo gauge.** Let `G` be
smooth, and let `f = ∑ᵢ fᵢ` belong to an `sl₂`-triple whose neutral element is the differential of
`2ρ^∨`. Let `φ : B → C` be a surjection of differential algebras with nilpotent kernel and `D + A` a
connection over `B`. Every `g ∈ G(C)` that takes the base change of `D + A` to an oper lifts to a
`g' ∈ G(B)` that takes `D + A` to an oper. -/
theorem _root_.IsSl2Triple.exists_mapValue_eq_and_isOper_pointGauge [Algebra.FormallySmooth k H]
    (hφ : Function.Surjective φ) (hker : IsNilpotent (RingHom.ker (φ : B →+* C)))
    (hD : ∀ x, E (φ x) = φ (D x)) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    {g : WithConv (H →ₐ[k] C)} (hA : IsOper e (E.pointGauge g (Derivation.mapValue φ A))) :
    ∃ g' : WithConv (H →ₐ[k] B), AlgHom.mapValue φ g' = g ∧ IsOper e (D.pointGauge g' A) := by
  obtain ⟨g₁, rfl⟩ := AlgHom.mapValue_surjective_of_formallySmooth hφ hker g
  rw [← mapValue_pointGauge D φ E hD] at hA
  obtain ⟨h, hh, hhA⟩ := t.exists_mapValue_eq_one_and_isOper_pointGauge (D := D) hφ hker
    (fun x hx ↦ by rw [← hD, hx, map_zero]) hA
  exact ⟨h * g₁, by rw [map_mul, hh, one_mul], by rwa [pointGauge_mul]⟩

end Congruence

end Derivation

namespace TauCeti.HopfAlgebra

open CategoryTheory
open scoped _root_.LaurentSeries

-- The coefficientwise `R`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe y

section Oper

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  (e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))
  {S S' : CommAlgCat.{y} R} (f : S' ⟶ S)

/-- **Opers on the trivial torsor over the punctured formal disc lift** along a surjection `S' → S`
of coefficient algebras with nilpotent kernel. -/
theorem operFunctor_map_surjective (hf : Function.Surjective f.hom)
    (hker : IsNilpotent (RingHom.ker (f.hom : S' →+* S))) :
    Function.Surjective ((operFunctor e).map f) := fun A ↦ by
  have hφ := HahnSeries.mapAlgHom_surjective (Γ := ℤ) hf
  have hφker := HahnSeries.isNilpotent_ker_mapAlgHom ℤ hker
  have : IsLocalHom ((HahnSeries.mapAlgHom f.hom : S'⸨X⸩ →ₐ[R] S⸨X⸩) : S'⸨X⸩ →+* S⸨X⸩) :=
    RingHom.isLocalHom_of_surjective_of_isNilpotent_ker' _ hφ hφker
  obtain ⟨A', hA', h⟩ := A.property.exists_mapValue_eq hφ
  exact ⟨⟨A', h⟩, Subtype.ext <| (coe_operFunctor_map_apply e f _).trans hA'⟩

end Oper

section Isomonodromy

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] [Algebra.FormallySmooth k H]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
  {S S' : CommAlgCat.{y} k}
include t

/-- **Isomorphisms between the connections of opers lift infinitesimally.** This is the lifting
property of the source and target maps of the isomonodromy groupoid of opers on the trivial torsor,
before opers are identified along oper isomorphisms. Let `S' → S` be a surjection of `k`-algebras
with nilpotent kernel. Suppose that `G` is smooth and that `f = ∑ᵢ fᵢ` belongs to an `sl₂`-triple
whose neutral element is the differential of `2ρ^∨`. Then base change of the isomonodromy groupoids
of these opers on the punctured disc is an isofibration: an isomorphism over `S⸨t⸩` between the
connections of two opers lifts to `S'⸨t⸩` as soon as a lift of one of the two opers is given. -/
theorem isIsofibration_operIsomonodromyGroupoidFunctor_map (f : S' ⟶ S)
    (hf : Function.Surjective f.hom)
    (hker : IsNilpotent (RingHom.ker (f.hom : S' →+* S))) :
    ((operIsomonodromyGroupoidFunctor e).map f).IsIsofibration := by
  refine (isIsofibration_isomonodromyGroupoidFunctor_map_iff (F := operFunctor e) _
    (fun f A ↦ (coe_operFunctor_map_apply e f A).symm) f).2 fun A A' g hg ↦ ?_
  have hD := relativeLaurentSeriesDerivation_mapAlgHom f.hom
  obtain ⟨g', rfl, hgA⟩ := t.exists_mapValue_eq_and_isOper_pointGauge
    (HahnSeries.mapAlgHom_surjective (Γ := ℤ) hf) (HahnSeries.isNilpotent_ker_mapAlgHom ℤ hker) hD
    (hg ▸ A'.property)
  exact ⟨⟨_, hgA⟩, g', rfl, Subtype.ext <| (coe_operFunctor_map_apply e f _).trans <|
    (Derivation.mapValue_pointGauge _ _ _ hD _ _).trans hg, loopGroup_map_apply k H f g'⟩

end Isomonodromy

end TauCeti.HopfAlgebra

