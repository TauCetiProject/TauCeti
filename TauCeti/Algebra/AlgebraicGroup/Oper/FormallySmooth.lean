/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Isomonodromy
import TauCeti.Algebra.AlgebraicGroup.Smooth.Points
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Exponential
import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
import TauCeti.RingTheory.HahnSeries.Ker
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Formal smoothness of opers and of their isomonodromy groupoid

Let `G = Spec H` be an affine group scheme over a field `k` of characteristic zero, with a
homomorphism `T → G` from the split torus of a root datum with a base, and let `φ : B → C` be a
surjection of differential `k`-algebras with nilpotent kernel. This file lifts opers and
isomorphisms between their connections from `C` to `B`.

* Opers lift (`Derivation.IsOper.exists_mapValue_eq`). An oper is `∑ᵢ ψᵢ fᵢ + v` with `ψᵢ` units and
  `v ∈ 𝔟 ⊗ C`, and units and elements of `𝔟 ⊗ C` lift.
* Let `D + A` be any connection over `B`, and let `g ∈ G(C)` take its base change to an oper. Then
  `g` lifts to `g' ∈ G(B)` taking `D + A` itself to an oper
  (`IsSl2Triple.exists_isOper_pointGauge_of_mapValue`). This is the infinitesimal lifting property
  of the map from opers to connections modulo gauge transformations.

For the second statement, first lift `g` to `G(B)` by smoothness of `G`. The transformed connection
is then an oper modulo the kernel of `φ`, and it is corrected by a point of `G(B)` that is trivial
modulo the kernel, by successive approximation
(`Derivation.exists_mem_congruenceSubgroup_pointGauge_sub_mem_baseChange_layer_zero`). The
correction exists because `f = ∑ᵢ fᵢ` belongs to a principal `sl₂`-triple, so that `𝔤 = 𝔟 + [f, 𝔤]`
compatibly with the grading by `2ρ^∨`. The same holds over `B` with `∑ᵢ ψᵢ fᵢ` in place of `f`, for
all units `ψᵢ` of `B`: multiply each weight space of the torus by a unit that depends only on the
weight, chosen so that the bracket with `f` becomes the bracket with `∑ᵢ ψᵢ fᵢ`. This does not need
a point of the torus with `αᵢ(t) = ψᵢ`, which exists in general only for adjoint root data.

On the punctured disc this says that the source map `Isom_Op → Op(D^×)`, which sends a pair of opers
with an isomorphism of their connections to the first oper, is formally smooth: its infinitesimal
lifting property is that base change of the isomonodromy groupoids along a surjection `S' → S` with
nilpotent kernel is an isofibration
(`TauCeti.HopfAlgebra.isIsofibration_operIsomonodromyGroupoidFunctor_map`). Isofibrations lift
isomorphisms with either endpoint prescribed, so this is also the statement for the target map.

Everything is stated for opers on the trivial torsor, before opers are identified along oper
isomorphisms.

## Main results

* `Derivation.HasOperSymbol.exists_mapValue_eq`, `Derivation.IsOper.exists_mapValue_eq`: opers lift
  along surjections with nil kernel, and connections with an oper symbol lift with prescribed symbol
  along all surjections.
* `IsSl2Triple.exists_mem_layer_add_lie_mem_of_isOper`: transversality of opers.
* `IsSl2Triple.exists_mapValue_eq_one_and_isOper_pointGauge`: a connection that is an oper modulo a
  nilpotent differential ideal becomes one after a gauge transformation trivial modulo that ideal.
* `IsSl2Triple.exists_isOper_pointGauge_of_mapValue`: gauge transformations to opers lift.
* `TauCeti.HopfAlgebra.operFunctor_map_surjective`: opers on the punctured disc lift along
  surjections with nilpotent kernel.
* `TauCeti.HopfAlgebra.isIsofibration_operIsomonodromyGroupoidFunctor_map`: so do isomorphisms of
  their connections, with either endpoint prescribed.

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

/-- The elements of a nilpotent kernel are nilpotent. -/
private theorem isNilpotent_of_isNilpotent_ker {R B C : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing C] [Algebra R C] {φ : B →ₐ[R] C}
    (hφ : IsNilpotent (RingHom.ker (φ : B →+* C))) (x : B) (hx : φ x = 0) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := hφ
  exact ⟨n, by simpa [hn] using Ideal.pow_mem_pow (I := RingHom.ker (φ : B →+* C)) hx n⟩

/-- For units `ψᵢ` indexed by the simple roots `αᵢ` there is a function `s` on the character
lattice, not a homomorphism in general, with `s (μ - αᵢ) = s μ * ψᵢ` for all `μ` and `i`. The root
datum need not be adjoint: choose `s` on each coset of the root lattice. -/
private theorem RootPairing.Base.exists_forall_sub_root_eq_mul {ι M N G : Type*} [AddCommGroup M]
    [AddCommGroup N] [CommGroup G] {P : RootDatum ι M N} (b : P.Base) (ψ : b.support → G) :
    ∃ s : M → G, ∀ μ (i : b.support), s (μ - P.root i) = s μ * ψ i := by
  have hv : LinearIndependent ℤ fun i : b.support ↦ P.root i := b.linearIndepOn_root
  let Λ := Submodule.span ℤ (Set.range fun i : b.support ↦ P.root i)
  let χ : Λ →ₗ[ℤ] Additive G := (Module.Basis.span hv).constr ℤ fun i ↦ .ofMul (ψ i)⁻¹
  have hmem (μ : M) : μ - (Submodule.Quotient.mk (p := Λ) μ).out ∈ Λ :=
    (Submodule.Quotient.eq Λ).1 (Quotient.out_eq _).symm
  refine ⟨fun μ ↦ (χ ⟨_, hmem μ⟩).toMul, fun μ i ↦ ?_⟩
  have hi : P.root i ∈ Λ := Submodule.subset_span ⟨i, rfl⟩
  have hχ : χ ⟨P.root i, hi⟩ = .ofMul (ψ i)⁻¹ := by
    rw [← (Module.Basis.span hv).constr_basis ℤ (fun i ↦ Additive.ofMul (ψ i)⁻¹) i]
    exact congrArg χ (Module.Basis.span_apply hv i).symm
  have hout : Submodule.Quotient.mk (p := Λ) (μ - P.root i) = Submodule.Quotient.mk μ :=
    (Submodule.Quotient.eq Λ).2 (by simpa using hi)
  have h : (⟨_, hmem (μ - P.root i)⟩ : Λ) = ⟨_, hmem μ⟩ - ⟨P.root i, hi⟩ :=
    Subtype.ext (by simp only [hout, Submodule.coe_sub]; abel)
  dsimp only
  rw [h, map_sub, hχ, toMul_sub, toMul_ofMul, div_inv_eq_mul]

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

/-- Lifting tensors along a surjection of coefficient algebras inside a base-changed submodule. -/
private theorem exists_mem_baseChange_rTensor_eq {V : Type*} [AddCommGroup V] [Module R V]
    (hφ : Function.Surjective φ) {p : Submodule R V} {y : C ⊗[R] V} (hy : y ∈ p.baseChange C) :
    ∃ x ∈ p.baseChange B, φ.toLinearMap.rTensor V x = y := by
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := φ.toLinearMap.rTensor_surjective p hφ z
  refine ⟨_, ⟨z, rfl⟩, ?_⟩
  induction z with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b v => simp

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
  obtain ⟨x, hx, rfl⟩ := exists_mem_baseChange_rTensor_eq hφ hv
  refine ⟨negSimpleTangent e ψ + tangentScalarExtensionEquiv x, ?_, ?_⟩
  · rw [map_add, mapValue_negSimpleTangent, mapValue_tangentScalarExtensionEquiv]
  · rwa [hasOperSymbol_negSimpleTangent_add_iff,
      BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff]

/-- **Opers lift** along a surjection of coefficient algebras whose kernel consists of nilpotent
elements. -/
theorem IsOper.exists_mapValue_eq (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 → IsNilpotent x)
    {A : Derivation R H (Bialgebra.CounitAlgebra R H C)} (h : IsOper e A) :
    ∃ A' : Derivation R H (Bialgebra.CounitAlgebra R H B),
      Derivation.mapValue φ A' = A ∧ IsOper e A' := by
  obtain ⟨ψ, hψ⟩ := (isOper_iff e).1 h
  have : IsLocalHom (φ : B →+* C) := RingHom.isLocalHom_of_surjective_of_isNilpotent_ker _ hφ hker
  choose ψ' hψ' using fun i ↦ hφ (ψ i)
  obtain ⟨A', hA', hs⟩ := HasOperSymbol.exists_mapValue_eq (e := e) (A := A) (ψ := ψ') hφ (by
    simpa [Function.comp_def, hψ'] using hψ)
  refine ⟨A', hA', hs.isOper_iff.2 fun i ↦ isUnit_of_map_unit (φ : B →+* C) _ ?_⟩
  simp [hψ']

attribute [local instance] adjointComodule in
/-- Transversality of opers for the weight filtration `F` of `𝔤` for `2ρ^∨`, given transversality to
`∑ᵢ fᵢ`. -/
private theorem exists_mem_layer_add_lie_mem_aux
    {F : LieFiltration ℤ R (Module.Dual R (Bialgebra.CotangentSpace R H))}
    (hF : ∀ n, F.layer n = (π.cocharacter (P.twoWeylCocharacter b)).weightFiltration
      (Module.Dual R (Bialgebra.CotangentSpace R H)) n) {i : ℤ}
    (h : ∀ x ∈ F.layer i, ∃ y ∈ F.layer (i + 2),
      x + ⁅y, ∑ j, (e j 1 : Module.Dual R (Bialgebra.CotangentSpace R H))⁆ ∈ F.layer 0)
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} (hA : IsOper e A) (hi : i < 0)
    {x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ (F.layer i).baseChange B) :
    ∃ y ∈ (F.layer (i + 2)).baseChange B,
      x + ⁅y, tangentScalarExtensionEquiv.symm A⁆ ∈ (F.layer (i + 1)).baseChange B := by
  classical
  -- The layers of `F` are sums of weight spaces of the torus.
  have hF' (n : ℤ) : F.layer n =
      ⨆ μ ∈ {μ | n ≤ DiagonalizableGroup.pairing μ (P.twoWeylCocharacter b)},
        adjointWeightSpace π μ := by
    rw [hF, BialgHom.weightFiltration_cocharacter]
    simp only [adjointWeightSpace_eq_weightSpace, Set.mem_ofPred_eq]
  obtain ⟨ψ, hψ⟩ := (isOper_iff e).1 hA
  obtain ⟨s, hs⟩ := b.exists_forall_sub_root_eq_mul ψ
  simp only [hF'] at h hx
  -- Rescaling the weight spaces carries `∑ᵢ fᵢ` to `∑ᵢ ψᵢ fᵢ`.
  obtain ⟨y, hy, hxy⟩ := exists_mem_baseChange_iSup_add_lie_sum_tmul_mem
    (isInternal_adjointWeightSpace π) (ψ := fun j ↦ (ψ j : B)) (s := fun μ ↦ s μ.toAdd)
    (τ := fun (j : b.support) μ ↦ μ * Multiplicative.ofAdd (-(P.root j)))
    (fun j μ y hy ↦ lie_mem_adjointWeightSpace_mul hy (e j 1).property) h
    (fun j μ ↦ by simpa [sub_eq_add_neg] using congrArg Units.val (hs μ.toAdd j)) hx
  simp only [← hF'] at hy hxy
  refine ⟨y, hy, ?_⟩
  -- The part of `A` in `𝔟 ⊗ B` contributes brackets of weight at least `i + 2`.
  have hv : tangentScalarExtensionEquiv.symm A -
      ∑ j, (ψ j : B) ⊗ₜ[R] (e j 1 : Module.Dual R (Bialgebra.CotangentSpace R H)) ∈
        (F.layer 0).baseChange B := by
    rw [hF, ← BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff,
      map_sub, LinearEquiv.apply_symm_apply, ← negSimpleTangent_apply]
    exact (hasOperSymbol_iff e).1 hψ
  have hyv : ⁅y, tangentScalarExtensionEquiv.symm A -
      ∑ j, (ψ j : B) ⊗ₜ[R] (e j 1 : Module.Dual R (Bialgebra.CotangentSpace R H))⁆ ∈
        (F.layer (i + 2)).baseChange B := by
    rw [← F.baseChange_layer B] at hy hv ⊢
    exact add_zero (i + 2) ▸ (F.baseChange B).lie_mem hy hv
  have := add_mem (Submodule.baseChange_mono B (F.antitone (by omega : i + 1 ≤ 0)) hxy)
    (Submodule.baseChange_mono B (F.antitone (by omega : i + 1 ≤ i + 2)) hyv)
  rwa [lie_sub, add_assoc, add_sub_cancel] at this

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
  refine exists_mem_layer_add_lie_mem_aux
    (fun n ↦ (BialgHom.weightFiltration_dual_cotangentSpace_eq_ofEigenspaceAd_layer _ n).symm)
    (fun x hx ↦ ?_) hA hi hx
  exact (t.exists_mem_layer_add_lie_mem_ker_ad_e hx).imp fun y hy ↦
    ⟨hy.1, t.ker_ad_e_le_layer_zero hy.2⟩

/-- **Correction to an oper.** Let `f = ∑ᵢ fᵢ` belong to an `sl₂`-triple whose neutral element is
the differential of `2ρ^∨`, and let `φ : B → C` be a surjection with nilpotent kernel stable under
`D`. A connection `D + A` over `B` whose image over `C` is an oper becomes an oper after a gauge
transformation by some `g ∈ G(B)` with trivial image in `G(C)`. -/
theorem _root_.IsSl2Triple.exists_mapValue_eq_one_and_isOper_pointGauge
    (hφ : Function.Surjective φ) (hker : IsNilpotent (RingHom.ker (φ : B →+* C)))
    (hD : ∀ x, φ x = 0 → φ (D x) = 0) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : IsOper e (Derivation.mapValue φ A)) :
    ∃ g : WithConv (H →ₐ[k] B), AlgHom.mapValue φ g = 1 ∧ IsOper e (D.pointGauge g A) := by
  obtain ⟨A₀, hA₀, h₀⟩ := hA.exists_mapValue_eq hφ (isNilpotent_of_isNilpotent_ker hker)
  obtain ⟨M, -, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := k)
  have hAA₀ : A - A₀ ∈ Bialgebra.congruenceTangent k H (RingHom.ker (φ : B →+* C)) :=
    Bialgebra.mem_congruenceTangent_iff.2 fun h ↦ by
      have := congrArg (fun d ↦ Bialgebra.CounitAlgebra.algEquivSelf k H C (d h)) hA₀
      simp only [mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map] at this
      rw [sub_apply, map_sub, RingHom.mem_ker, map_sub]
      exact sub_eq_zero.2 this.symm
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
theorem _root_.IsSl2Triple.exists_isOper_pointGauge_of_mapValue [Algebra.FormallySmooth k H]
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

/-- **Opers on the punctured formal disc lift** along a surjection `S' → S` of coefficient algebras
with nilpotent kernel. -/
theorem operFunctor_map_surjective (hf : Function.Surjective f.hom)
    (hker : IsNilpotent (RingHom.ker (f.hom : S' →+* S))) :
    Function.Surjective ((operFunctor e).map f) := fun A ↦ by
  have hφ := HahnSeries.mapAlgHom_surjective ℤ hf
  have hφker := HahnSeries.isNilpotent_ker_mapAlgHom ℤ hker
  obtain ⟨A', hA', h⟩ := A.property.exists_mapValue_eq hφ (isNilpotent_of_isNilpotent_ker hφker)
  exact ⟨⟨A', h⟩, Subtype.ext hA'⟩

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

/-- **The isomonodromy groupoid of opers is formally smooth over the opers.** Let `S' → S` be a
surjection of `k`-algebras with nilpotent kernel. Suppose that `G` is smooth and that `f = ∑ᵢ fᵢ`
belongs to an `sl₂`-triple whose neutral element is the differential of `2ρ^∨`. Then base change of
the isomonodromy groupoids of opers on the punctured disc is an isofibration: an isomorphism over
`S⸨t⸩` between the connections of two opers lifts to `S'⸨t⸩` as soon as a lift of one of the two
opers is given. -/
theorem isIsofibration_operIsomonodromyGroupoidFunctor_map (f : S' ⟶ S)
    (hf : Function.Surjective f.hom)
    (hker : IsNilpotent (RingHom.ker (f.hom : S' →+* S))) :
    ((operIsomonodromyGroupoidFunctor e).map f).IsIsofibration := by
  refine (isIsofibration_isomonodromyGroupoidFunctor_map_iff (F := operFunctor e) _
    (fun f A ↦ (coe_operFunctor_map_apply e f A).symm) f).2 fun A A' g hg ↦ ?_
  have hD := relativeLaurentSeriesDerivation_mapAlgHom f.hom
  obtain ⟨g', rfl, hgA⟩ := t.exists_isOper_pointGauge_of_mapValue
    (HahnSeries.mapAlgHom_surjective ℤ hf) (HahnSeries.isNilpotent_ker_mapAlgHom ℤ hker) hD
    (hg ▸ A'.property)
  exact ⟨⟨_, hgA⟩, g', rfl, Subtype.ext <| (coe_operFunctor_map_apply e f _).trans <|
    (Derivation.mapValue_pointGauge _ _ _ hD _ _).trans hg, rfl⟩

end Isomonodromy

end TauCeti.HopfAlgebra

