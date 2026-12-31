/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative

/-!
# Weight spaces of a system of root groups

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and suppose that the cotangent space of `G` at the identity is projective. A system of root
groups `x_i : 𝔾ₐ → G` for `T` and a root datum `P` determines the weight decomposition of `Lie G`
under `T`: the weight space of weight `1` is `Lie T`, the weight space of a root `α_i` is the image
of the differential of `x_i` and hence free of rank one, and all other weight spaces vanish.

By definition `Lie G` is the sum of `Lie T` and the images of the differentials of the `x_i`. These
lie in the weight spaces of weight `1` and `α_i`, which are independent, so they fill them and leave
no room for other weights. Neither the relation between opposite root groups nor any property of the
fibres of `G` is used.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.rootSpaceEquiv`: the linear equivalence from `R` to the
  weight space of `α_i` given by the differential of `x_i`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.adjointWeightSpace_root`: the weight space of `α_i` is the
  image of the differential of `x_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.adjointWeightSpace_one`: the weight space of weight `1` is
  `Lie T`.
* `TauCeti.SplitMaximalTorus.RootGroups.tangentScalarExtensionEquiv_tmul_rootSpaceEquiv`: the
  tangent vectors with values in the weight space of `α_i`, over an `R`-algebra.
* `TauCeti.SplitMaximalTorus.RootGroups.nontrivialAdjointWeights_subset_range_root`: every
  nontrivial weight of `T` on `Lie G` is a root of `P`.
* `TauCeti.SplitMaximalTorus.RootGroups.nontrivialAdjointWeights_eq_range_root`: over a nonzero ring
  the nontrivial weights are exactly the roots.
* `TauCeti.SplitMaximalTorus.RootGroups.nontrivialAdjointWeights_baseChange_eq_range_root`: the
  nontrivial weights of a nontrivial base change of `T` are the roots, if the cotangent space of the
  base change of `G` is projective too.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13
  (splittings of a reductive group, with constant roots and free root spaces).
* B. Conrad, *Reductive group schemes*, Definition 5.1.1 (split reductive groups, with free root
  spaces).
-/

public section

open TauCeti.AdditiveGroup
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

/-- The weight spaces of `1` and of the roots, indexed together. -/
private theorem adjointWeightSpace_option_elim (k : Option ι) :
    Derivation.adjointWeightSpace T.coordinateMap.hom
        (k.elim 1 fun i ↦ .ofAdd (P.root i)) =
      k.elim (LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom))
        fun i ↦ LinearMap.range (Derivation.dualCotangentMap (D.rootHom i).hom) := by
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  have hinj : Function.Injective fun k : Option ι ↦
      k.elim (1 : SplitTorus.characterGroup (ULift.{u} (Fin r))) fun i ↦ .ofAdd (P.root i) :=
    Option.injective_iff.mpr ⟨Multiplicative.ofAdd.injective.comp P.root.injective, by
      rintro ⟨i, hi⟩
      exact P.ne_zero i (Multiplicative.ofAdd.injective hi)⟩
  have hind := (Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSupIndep
  have hone : LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) ≤
      Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
    simpa only [BialgHom.id_comp] using
      T.coordinateMap.hom.range_dualCotangentMap_le_adjointWeightSpace_one (.id R _)
  have htop := (iSup_option_elim _ _).trans D.range_sup_iSup_range_eq_top
  refine (congrFun (((hind.comp hinj).le_iff_eq_of_iSup_eq_top htop).mp ?_) k).symm
  rintro (_ | i)
  · exact hone
  · exact (D.hasConjugationWeight i).range_dualCotangentMap_le

/-- **The root space of `α_i` is the image of the differential of the root group `x_i`.** -/
theorem adjointWeightSpace_root (i : ι) :
    Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)) =
      LinearMap.range (Derivation.dualCotangentMap (D.rootHom i).hom) :=
  D.adjointWeightSpace_option_elim (some i)

include D in
/-- **The weight space of weight `1` is `Lie T`**, if `T` has a system of root groups. -/
theorem adjointWeightSpace_one :
    Derivation.adjointWeightSpace T.coordinateMap.hom 1 =
      LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) :=
  D.adjointWeightSpace_option_elim none

/-- The differential of the root group `x_i`, as a linear equivalence from `R` to the root space of
`α_i`. In particular this root space is free of rank one. -/
noncomputable def rootSpaceEquiv (i : ι) :
    R ≃ₗ[R] Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)) :=
  -- Restrict scalars before specializing to B = R, so both maps use the base-ring action.
  let cotangentDuality (B : Type u) [Ring B] [Algebra R B] :=
    (Derivation.cotangentLinearEquiv (R := R) (A := SymmetricAlgebra R R)
      (B := B)).symm.restrictScalars R
  (gaTangentLinearEquiv (R := R) (B := R)).symm ≪≫ₗ cotangentDuality R ≪≫ₗ
    LinearEquiv.ofInjective (Derivation.dualCotangentMap (D.rootHom i).hom)
      ((D.rootHom i).hom.dualCotangentMap_injective_of_surjective (D.rootHom_surjective i)) ≪≫ₗ
    LinearEquiv.ofEq _ _ (D.adjointWeightSpace_root i).symm

/-- The equivalence `rootSpaceEquiv` sends `c` to the image under the differential of `x_i` of the
tangent vector of `𝔾ₐ` with coordinate `c`. -/
theorem coe_rootSpaceEquiv_apply_eq_dualCotangentMap (i : ι) (c : R) :
    (D.rootSpaceEquiv i c : Module.Dual R (Bialgebra.CotangentSpace R H)) =
      Derivation.dualCotangentMap (D.rootHom i).hom
        (Derivation.cotangentLinearEquiv.symm (gaTangentLinearEquiv.symm c)) := by
  simp only [rootSpaceEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply, LinearEquiv.restrictScalars_apply]

/-- The tangent vector `rootSpaceEquiv i c` takes a function `a` on `G` to `c` times the linear
coefficient of `a ∘ x_i`. -/
@[simp↓]
theorem rootSpaceEquiv_apply_cotangentMap (i : ι) (c : R) (a : H) :
    (D.rootSpaceEquiv i c : Module.Dual R (Bialgebra.CotangentSpace R H))
        (Bialgebra.cotangentMap R H a) =
      coeff R 1 ((D.rootHom i).hom a) • c := by
  rw [coe_rootSpaceEquiv_apply_eq_dualCotangentMap, Derivation.dualCotangentMap_apply_cotangentMap,
    cotangentLinearEquiv_symm_gaTangentLinearEquiv_symm_apply_cotangentMap]

/-- **Tangent vectors with values in the root space.** For `b` in an `R`-algebra `B`, the scalar
extension `b ⊗ c X_i` is the multiple `c b` of the image of the unit tangent vector of `𝔾ₐ` under
the differential of `x_i` over `B`. -/
theorem tangentScalarExtensionEquiv_tmul_rootSpaceEquiv {B : Type*} [CommRing B] [Algebra R B]
    (i : ι) (b : B) (c : R) :
    Derivation.tangentScalarExtensionEquiv (b ⊗ₜ[R]
        (D.rootSpaceEquiv i c : Module.Dual R (Bialgebra.CotangentSpace R H))) =
      (c • b) • derivationComp (B := B) (D.rootHom i).hom (gaTangentLinearEquiv.symm 1) := by
  -- The vector `c X_i` is `c` times the image of the unit tangent vector over `R`.
  have h : (D.rootSpaceEquiv i c : Module.Dual R (Bialgebra.CotangentSpace R H)) =
      c • Derivation.cotangentLinearEquiv.symm
        (derivationComp (D.rootHom i).hom (gaTangentLinearEquiv.symm 1)) := by
    have hc : Derivation.cotangentLinearEquiv
        (D.rootSpaceEquiv i c : Module.Dual R (Bialgebra.CotangentSpace R H)) =
          derivationComp (D.rootHom i).hom (gaTangentLinearEquiv.symm c) := by
      rw [coe_rootSpaceEquiv_apply_eq_dualCotangentMap,
        Derivation.cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply]
    rw [(LinearEquiv.eq_symm_apply _).mpr hc, derivationComp_eq_smul,
      LinearEquiv.apply_symm_apply, map_smul]
  rw [h, ← TensorProduct.smul_tmul, tangentScalarExtensionEquiv_tmul_derivationComp,
    derivationComp_eq_smul, LinearEquiv.apply_symm_apply]

include D in
/-- **Every nontrivial weight of `T` on `Lie G` is a root**, if `T` has a system of root groups. -/
theorem nontrivialAdjointWeights_subset_range_root :
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i) := by
  intro α hα
  obtain ⟨hα1, hα⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  have htop : ⨆ χ ∈ insert 1 (Set.range fun i ↦ Multiplicative.ofAdd (P.root i)),
      Derivation.adjointWeightSpace T.coordinateMap.hom χ = ⊤ := by
    rw [iSup_insert, iSup_range, D.adjointWeightSpace_one]
    exact (congrArg _ (iSup_congr D.adjointWeightSpace_root)).trans D.range_sup_iSup_range_eq_top
  by_contra h
  exact hα ((Derivation.iSup_adjointWeightSpace_eq_top_iff _ _).mp htop α
    fun h' ↦ h (h'.resolve_left hα1))

include D in
/-- **Over a nonzero ring the nontrivial weights of `T` on `Lie G` are the roots**, if `T` has a
system of root groups. Over the zero ring every weight space vanishes, but `P` can have roots. -/
theorem nontrivialAdjointWeights_eq_range_root [Nontrivial R] :
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i) := by
  refine D.nontrivialAdjointWeights_subset_range_root.antisymm ?_
  rintro _ ⟨i, rfl⟩
  refine Derivation.mem_nontrivialAdjointWeights.mpr
    ⟨fun h ↦ P.ne_zero i (Multiplicative.ofAdd.injective h), fun h ↦ ?_⟩
  have := (D.rootSpaceEquiv i).toEquiv.nontrivial_congr.mp inferInstance
  exact Submodule.nontrivial_iff_ne_bot.mp this h

include D in
/-- **The roots do not change under base change**: if the cotangent space of `G` at the identity is
projective (for example, if `G` is smooth) and `T` has a system of root groups for `P`, then the
nontrivial adjoint weights of the base change of `T` to any nontrivial ring `S` over which the
cotangent space is again projective are the roots of `P`. The map `R → S` need not be injective,
since the root spaces are free. -/
theorem nontrivialAdjointWeights_baseChange_eq_range_root
    (S : Type u) [CommRing S] [Algebra R S] [Nontrivial S]
    [Module.Projective S (Bialgebra.CotangentSpace S (S ⊗[R] H))] :
    Derivation.nontrivialAdjointWeights (T.baseChange S).coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i) := by
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  rw [← D.nontrivialAdjointWeights_eq_range_root]
  refine Set.Subset.antisymm (fun α hα ↦ ?_) fun α hα ↦ ?_
  · rw [Derivation.mem_nontrivialAdjointWeights] at hα ⊢
    refine ⟨hα.1, fun h ↦ hα.2 ?_⟩
    rw [adjointWeightSpace_baseChange, h, Submodule.baseChange_bot, Submodule.map_bot]
  · rw [D.nontrivialAdjointWeights_eq_range_root] at hα
    obtain ⟨i, hi⟩ := hα
    have e : R ≃ₗ[R] Derivation.adjointWeightSpace T.coordinateMap.hom α := hi ▸ D.rootSpaceEquiv i
    have : Module.Free R (Derivation.adjointWeightSpace T.coordinateMap.hom α) := .of_equiv e
    refine Derivation.mem_nontrivialAdjointWeights.mpr
      ⟨fun h ↦ P.ne_zero i (Multiplicative.ofAdd.injective (hi.trans h)), fun h ↦ ?_⟩
    have hrank := finrank_adjointWeightSpace_baseChange S T α
    rw [h, finrank_bot, ← e.finrank_eq, Module.finrank_self] at hrank
    exact zero_ne_one hrank

end TauCeti.SplitMaximalTorus.RootGroups
