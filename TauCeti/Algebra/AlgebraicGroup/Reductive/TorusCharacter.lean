/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Restriction
import TauCeti.Algebra.AlgebraicGroup.Reductive.Integration
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Reductive.WeylInvariant
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Descent
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Characters of a reductive group as characters of a maximal torus

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero and
let `T` be a maximal torus. Restriction to `T` identifies the characters of `G` with the characters
of `T` that are fixed by the Weyl group.

Restriction is injective in every characteristic
(`TauCeti.HopfIdeal.IsMaximalTorus.mapGroupLike_mkQuotient_injective`), and its image consists of
Weyl-invariant characters because a character of `G` is a class function. Conversely, let `x` be a
Weyl-invariant character of `T`. The linear form on `Lie G` which is the differential of `x` on
`Lie T`, and zero on the root spaces, is a homomorphism of Lie algebras. For this one needs that the
differential of `x` vanishes on `Lie T ∩ [Lie G, Lie G]`. Let `h` be an element of this
intersection. The sum of its Weyl orbit lies in `[Lie G, Lie G]`, and it is central, because the
Weyl orbit of every root sums to zero. So this sum is zero. As the differential of `x` is Weyl
invariant, it vanishes at `h`. The homomorphism `Lie G → Lie 𝔾ₘ` then integrates to a character of
`G` which extends `x` (`TauCeti.SplitMaximalTorus.existsUnique_derivationCompLieHom_eq`).

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.prod_weylGroup_apply_eq_one`: the Weyl orbit of a root sums
  to zero, in every characteristic.
* `TauCeti.reductiveCommHopfAlgProperty.exists_map_groupLike_eq_single_iff`: a character of a
  maximal torus extends to the reductive group exactly when the Weyl group fixes it, in
  characteristic zero.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §14.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 19 and 21.
-/

public section

open CategoryTheory Module WithConv

universe u w

namespace TauCeti

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace reductiveCommHopfAlgProperty

variable [IsAlgClosed k]

/-- **The Weyl orbit of a root sums to zero**, counted with multiplicity: for a maximal torus
`D(X)` of a reductive group over an algebraically closed field of any characteristic, the product in
`X` of the images of a root under the elements of the Weyl group is trivial. -/
theorem prod_weylGroup_apply_eq_one (hH : reductiveCommHopfAlgProperty k H) {X : Type w}
    [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    [Fintype (BialgHom.weylGroup π hπ)] {α : X} (hα : α ∈ Derivation.nontrivialAdjointWeights π) :
    ∏ w : BialgHom.weylGroup π hπ, w.val α = 1 := by
  have := DiagonalizableGroup.free_additive_of_torus_quotient π hπ rfl hT.torus
  -- It suffices that every cocharacter `ψ` kills the product.
  suffices h : ∀ ψ : X →* Multiplicative ℤ, ψ (∏ w : BialgHom.weylGroup π hπ, w.val α) = 1 by
    refine Additive.ofMul.injective ((Free.chooseBasis ℤ (Additive X)).ext_elem fun i ↦ ?_)
    simpa using congrArg Multiplicative.toAdd
      (h (AddMonoidHom.toMultiplicativeRight
        ((Free.chooseBasis ℤ (Additive X)).coord i).toAddMonoidHom))
  intro ψ
  -- The sum of the Weyl orbit of `ψ` is Weyl invariant, so it is central and kills `α`.
  let ψ' := ∏ w : BialgHom.weylGroup π hπ, ψ.comp w.val.toMonoidHom
  have hψ' (w) (hw : w ∈ BialgHom.weylGroup π hπ) : ψ'.comp w.toMonoidHom = ψ' := by
    refine MonoidHom.ext fun χ ↦ ?_
    simp only [ψ', MonoidHom.comp_apply, prod_apply]
    exact Fintype.prod_equiv (Equiv.mulRight ⟨w, hw⟩) _ _ fun _ ↦ rfl
  have hc := hH.isCentralPoint_cocharacter_of_forall_comp_eq π hπ hT hψ'
  rw [← BialgHom.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint,
    BialgHom.leviDefiningHopfIdeal_cocharacter_eq_bot_iff hH.geometricallyConnected] at hc
  rw [map_prod]
  simpa [ψ', DiagonalizableGroup.pairing_def, ← toAdd_prod] using hc α hα

variable [CharZero k]

attribute [local instance] Derivation.adjointComodule in
/-- **Weyl-invariant characters vanish on the toral part of the derived algebra.** -/
private theorem apply_eq_zero_of_tangentVector_mem_derivedSeries
    (hH : reductiveCommHopfAlgProperty k H) {X : Type w} [AddCommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)} (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ)) {x : X}
    (hx : ∀ w ∈ BialgHom.weylGroup π hπ, w (.ofAdd x) = .ofAdd x) {c : X →ₗ[ℤ] k}
    (hc : BialgHom.tangentVector π c ∈
      LieAlgebra.derivedSeries k (Dual k (Bialgebra.CotangentSpace k H)) 1) : c x = 0 := by
  classical
  have := hH.hasCentralRadical_dual_cotangentSpace
  let W := BialgHom.weylGroup π hπ
  have : Fintype W := Fintype.ofFinite _
  -- The sum `c'` of the Weyl orbit of `c`.
  let a (w : W) : X →ₗ[ℤ] k :=
    c ∘ₗ (AddMonoidHom.toMultiplicative.symm w.val.toMonoidHom).toIntLinearMap
  -- Both sides are the composite of `c` and `w`, in additive and in multiplicative notation.
  have ha (w : W) (y : X) : a w y = c (w.val (Multiplicative.ofAdd y)).toAdd := rfl
  have had (w : W) : BialgHom.tangentVector π (a w) ∈
      LieAlgebra.derivedSeries k (Dual k (Bialgebra.CotangentSpace k H)) 1 := by
    obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp
      w.property
    have h := BialgHom.basePointsRepresentation_inv_tangentVector π hπ g c
    rw [hg, ← Derivation.basePointsAdjointLieEquiv_apply] at h
    rw [← h]
    exact LieIdeal.derivedSeries_map_le (f := (Derivation.basePointsAdjointLieEquiv
      (g : WithConv (H →ₐ[k] k))⁻¹).toLieHom) 1 (LieIdeal.mem_map hc)
  let c' := ∑ w, a w
  have hroot {α : X} (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights π) :
      c' α = 0 := by
    have h := congrArg (fun y ↦ c y.toAdd) (hH.prod_weylGroup_apply_eq_one hπ hT hα)
    simpa [c', ha, toAdd_prod] using h
  -- The tangent vector of `c'` is central and lies in the derived algebra, so it is zero.
  have hc'0 : BialgHom.tangentVector π c' = 0 := by
    rw [← LieSubmodule.mem_bot (R := k) (L := Dual k (Bialgebra.CotangentSpace k H)),
      ← center_inf_derivedSeries_eq_bot]
    refine ⟨(LieModule.mem_maxTrivSubmodule k _ _ _).mpr fun y ↦ ?_, ?_⟩
    · rw [← lie_skew, neg_eq_zero]
      have hy : y ∈ ⨆ α, Derivation.adjointWeightSpace π α :=
        (Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top ▸ Submodule.mem_top
      induction hy using Submodule.iSup_induction' with
      | mem α y hy =>
        rw [BialgHom.lie_tangentVector (x := α.toAdd) π c' hy]
        by_cases hα : α = 1
        · rw [hα, toAdd_one, map_zero, zero_smul]
        by_cases hα' : α ∈ Derivation.nontrivialAdjointWeights π
        · rw [hroot (α := α.toAdd) hα', zero_smul]
        · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hα hα',
            Submodule.mem_bot] at hy
          rw [hy, smul_zero]
      | zero => rw [lie_zero]
      | add y z _ _ hy hz => rw [lie_add, hy, hz, add_zero]
    · rw [map_sum]
      exact sum_mem fun w _ ↦ had w
  have h0 : c' = 0 := BialgHom.tangentVector_injective π hπ (by rw [hc'0, map_zero])
  have hxw (w : W) : a w x = c x := by rw [ha, hx _ w.property, toAdd_ofAdd]
  simpa [c', hxw] using LinearMap.congr_fun h0 x

/-- If `Lie T` is the whole weight space of weight `1`, then a Weyl-invariant character `x` of the
maximal torus `T` extends to a linear form on the Lie algebra of the group which vanishes on all
brackets. -/
private theorem exists_linearMap_tangentVector_eq (hH : reductiveCommHopfAlgProperty k H)
    {X : Type w} [AddCommGroup X] {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)}
    (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    (hone : Derivation.adjointWeightSpace π 1 = LinearMap.range (BialgHom.tangentVector π)) {x : X}
    (hx : ∀ w ∈ BialgHom.weylGroup π hπ, w (.ofAdd x) = .ofAdd x) :
    ∃ L : Dual k (Bialgebra.CotangentSpace k H) →ₗ[k] k,
      (∀ c, L (BialgHom.tangentVector π c) = c x) ∧
        ∀ y z : Dual k (Bialgebra.CotangentSpace k H), L ⁅y, z⁆ = 0 := by
  classical
  have hcompl := BialgHom.isCompl_adjointWeightSpace π 1
  rw [hone] at hcompl
  let e := LinearEquiv.ofInjective _ (BialgHom.tangentVector_injective π hπ)
  let L : Dual k (Bialgebra.CotangentSpace k H) →ₗ[k] k :=
    LinearMap.applyₗ' k x ∘ₗ e.symm.toLinearMap ∘ₗ Submodule.projectionOnto _ _ hcompl
  have hL₁ (c) : L (BialgHom.tangentVector π c) = c x := by
    have h : Submodule.projectionOnto _ _ hcompl (BialgHom.tangentVector π c) = e c :=
      Submodule.projectionOnto_apply_left hcompl (e c)
    simp [L, h]
  have hL (α) (hα : α ≠ 1) {y} (hy : y ∈ Derivation.adjointWeightSpace π α) : L y = 0 := by
    have h : Submodule.projectionOnto _ _ hcompl y = 0 :=
      (Submodule.projectionOnto_apply_eq_zero_iff hcompl).mpr <|
      Submodule.mem_iSup_of_mem α <| Submodule.mem_iSup_of_mem hα hy
    simp [L, h]
  refine ⟨L, hL₁, fun y z ↦ ?_⟩
  have htop := (Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top
  have hy : y ∈ ⨆ α, Derivation.adjointWeightSpace π α := htop ▸ Submodule.mem_top
  have hz : z ∈ ⨆ α, Derivation.adjointWeightSpace π α := htop ▸ Submodule.mem_top
  induction hy using Submodule.iSup_induction' with
  | mem α y hy =>
    induction hz using Submodule.iSup_induction' with
    | mem β z hz =>
      have h := Derivation.lie_mem_adjointWeightSpace_mul hy hz
      by_cases hαβ : α * β = 1
      · rw [hαβ, hone] at h
        obtain ⟨c, hc⟩ := h
        rw [← hc, hL₁]
        refine hH.apply_eq_zero_of_tangentVector_mem_derivedSeries hπ hT hx ?_
        rw [hc]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top z)
      · exact hL _ hαβ h
    | zero => rw [lie_zero, map_zero]
    | add z z' _ _ hz hz' => rw [lie_add, map_add, hz, hz', add_zero]
  | zero => rw [zero_lie, map_zero]
  | add y y' _ _ hy hy' => rw [add_lie, map_add, hy, hy', add_zero]

/-- A Weyl-invariant character of a chosen split maximal torus extends to a character of the
group. -/
private theorem exists_groupLike_of_splitMaximalTorus (hH : reductiveCommHopfAlgProperty k H)
    {r : ℕ} (T : SplitMaximalTorus k H.obj r) {x : ULift.{u} (Fin r) →₀ ℤ}
    (hx : ∀ w ∈ BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      T.coordinateMap.hom T.surjective, w (.ofAdd x) = .ofAdd x) :
    ∃ χ : _root_.GroupLike k H, T.coordinateMap.hom (χ : H) =
      MonoidAlgebra.single (Multiplicative.ofAdd x) 1 := by
  let π : H →ₐc[k] MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) := T.coordinateMap.hom
  obtain ⟨L, hL, hLie⟩ := hH.exists_linearMap_tangentVector_eq (π := π) T.surjective
    (T.definingIdeal_eq_kerOfSurjective ▸ T.isMaximalTorus_definingIdeal)
    (Submodule.ext fun _ ↦ T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH) hx
  let M := _root_.CommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))
  -- The homomorphism of Lie algebras from `Lie G` to `Lie 𝔾ₘ` given by `L`.
  let ℓ : Dual k (Bialgebra.CotangentSpace k H) →ₗ⁅k⁆
      Derivation k M (Bialgebra.CounitAlgebra k M k) :=
    { (DiagonalizableGroup.tangentLinearEquiv k ℤ k).symm.toLinearMap ∘ₗ
        LinearMap.toSpanSingleton k _ (Algebra.linearMap ℤ k) ∘ₗ L with
      map_lie' := fun {y z} ↦ by simp [hLie, trivial_lie_zero] }
  let θ := ℓ.comp (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm.toLieHom
  have hθ (y) : θ (Derivation.cotangentLinearEquiv (B := k) y) =
      (DiagonalizableGroup.tangentLinearEquiv k ℤ k).symm (L y • Algebra.linearMap ℤ k) := by
    rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, Derivation.cotangentDualLieEquiv_symm_apply,
      LinearEquiv.symm_apply_apply]
    -- This is the composite of linear maps by which `ℓ` is defined.
    rfl
  let φ : MonoidAlgebra k (Multiplicative ℤ) →ₐc[k]
      MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
    MonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.toMultiplicative (zmultiplesHom _ x))
  have hφ : θ.comp (derivationCompLieHom (B := k) π) = derivationCompLieHom (B := k) φ := by
    refine LieHom.ext fun d ↦ (DiagonalizableGroup.tangentLinearEquiv k ℤ k).injective ?_
    obtain ⟨c, rfl⟩ := (DiagonalizableGroup.tangentLinearEquiv k
      (ULift.{u} (Fin r) →₀ ℤ) k).symm.surjective d
    rw [LieHom.comp_apply, derivationCompLieHom_apply, derivationCompLieHom_apply,
      ← BialgHom.cotangentLinearEquiv_tangentVector, hθ,
      DiagonalizableGroup.tangentLinearEquiv_derivationComp_mapDomainBialgHom,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hL]
    ext
    simp
  obtain ⟨f, ⟨-, hf⟩, -⟩ := T.existsUnique_derivationCompLieHom_eq hH θ
    (_root_.CommHopfAlgCat.ofHom φ) hφ
  refine ⟨f.hom.mapGroupLike ⟨MonoidAlgebra.single (.ofAdd 1) 1,
    MonoidAlgebra.isGroupLikeElem_single_one _⟩, ?_⟩
  rw [BialgHom.val_mapGroupLike, ← _root_.CommHopfAlgCat.comp_apply, hf]
  refine (MonoidAlgebra.mapDomain_single ..).trans ?_
  simp

/-- **The characters of a reductive group are the Weyl-invariant characters of a maximal torus.**
Let `G` be a reductive group over an algebraically closed field of characteristic zero, and let the
closed subgroup `D(X)`, with coordinate map `π`, be a maximal torus. A character `x` of `D(X)` is
the restriction of a character of `G` exactly when the Weyl group fixes it. -/
theorem exists_map_groupLike_eq_single_iff (hH : reductiveCommHopfAlgProperty k H) {X : Type w}
    [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ)) {x : X} :
    (∃ χ : _root_.GroupLike k H, π χ = MonoidAlgebra.single x 1) ↔
      ∀ w ∈ BialgHom.weylGroup π hπ, w x = x := by
  refine ⟨fun ⟨χ, hχ⟩ w hw ↦
    BialgHom.apply_eq_self_of_mem_weylGroup_of_map_eq_single π hπ hw χ hχ, fun hx ↦ ?_⟩
  -- Identify `X` with the character lattice of a split maximal torus.
  obtain ⟨r, T, hTπ⟩ : ∃ r, ∃ T : SplitMaximalTorus k H.obj r,
      T.definingIdeal = HopfIdeal.kerOfSurjective π hπ := ⟨_, hT.exists_splitMaximalTorus⟩
  let ρ : H →ₐc[k] MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) := T.coordinateMap.hom
  have hker (a : H) : ρ a = 0 ↔ π a = 0 := by
    rw [← HopfIdeal.mem_kerOfSurjective π hπ, ← hTπ]
    exact (T.mem_definingIdeal a).symm
  obtain ⟨u, hu, -⟩ := BialgHom.existsUnique_mulEquiv_mapDomainBialgHom_comp_eq_of_surjective
    π ρ hπ T.surjective fun a b ↦ by rw [← sub_eq_zero, ← map_sub, hker, map_sub, sub_eq_zero]
  have hconj : ρ.IsConjugationEquiv π u := by
    rw [← hu, ← MonoidAlgebra.domCongrBialgEquiv_toBialgHom]
    exact BialgHom.isConjugationEquiv_domCongr ρ u
  obtain ⟨y, rfl⟩ := u.surjective x
  obtain ⟨χ, hχ⟩ := hH.exists_groupLike_of_splitMaximalTorus T (x := y.toAdd) fun w hw ↦
    u.injective <| by
      simpa using hx _ ((hconj.symm_trans_trans_mem_weylGroup_iff T.surjective hπ).mpr hw)
  refine ⟨χ, (DFunLike.congr_fun hu (χ : H)).symm.trans ?_⟩
  rw [BialgHom.comp_apply, show ρ χ = _ from hχ]
  exact MonoidAlgebra.mapDomain_single ..

end reductiveCommHopfAlgProperty

end TauCeti
