/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Values
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.LinearAlgebra.RootSystem.Basic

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
fibres of `G` is used. If `G` is a smooth connected group over a field, it follows that every closed
central subgroup of `G` is contained in `T`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.rootSpaceEquiv`: the linear equivalence from `R` to the
  weight space of `α_i` given by the differential of `x_i`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.adjointWeightSpace_root`: the weight space of `α_i` is the
  image of the differential of `x_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.adjointWeightSpace_one`: the weight space of weight `1` is
  `Lie T`. `TauCeti.SplitMaximalTorus.RootGroups.mem_adjointWeightSpace_one_iff` states this for the
  Lie algebra of the closed subgroup `T`.
* `TauCeti.SplitMaximalTorus.RootGroups.adjointWeightSpace_root_eq_span`: the weight space of `α_i`
  is spanned by one vector.
* `TauCeti.SplitMaximalTorus.RootGroups.mem_tangentTensor_adjointWeightSpace_one_iff`: the tangent
  vectors in `V ⊗ 𝔤_1`, for the weight space `𝔤_1` of weight `1`, are those of `T` with values in
  `V`.
* `TauCeti.SplitMaximalTorus.RootGroups.tangentScalarExtensionEquiv_tmul_rootSpaceEquiv`: the
  tangent vectors with values in the weight space of `α_i`, over an `R`-algebra.
* `TauCeti.SplitMaximalTorus.RootGroups.nontrivialAdjointWeights_subset_range_root`: every
  nontrivial weight of `T` on `Lie G` is a root of `P`.
* `TauCeti.SplitMaximalTorus.RootGroups.nontrivialAdjointWeights_baseChange_subset_range_root`: the
  same after every base change.
* `TauCeti.SplitMaximalTorus.RootGroups.nontrivialAdjointWeights_eq_range_root`: over a nonzero ring
  the nontrivial weights are exactly the roots.
* `TauCeti.SplitMaximalTorus.RootGroups.finite_index`: over a nonzero ring `P` has finitely many
  roots.
* `TauCeti.SplitMaximalTorus.RootGroups.adjointWeightSpace_ofAdd_root_pow_eq_bot`: if `P` is
  reduced, then `n α_i` with `n ≥ 2` is not a weight.
* `TauCeti.SplitMaximalTorus.RootGroups.definingIdeal_le_of_isCentral`: closed central subgroups of
  a smooth connected group over a field are contained in `T`.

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
  have hind := (Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSupIndep
  have htop := (iSup_option_elim _ _).trans D.range_sup_iSup_range_eq_top
  refine (congrFun (((hind.comp P.option_elim_ofAdd_root_injective).le_iff_eq_of_iSup_eq_top
    htop).mp ?_) k).symm
  rintro (_ | i)
  · exact T.coordinateMap.hom.range_dualCotangentMap_self_le_adjointWeightSpace_one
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

include D in
/-- The weight space of weight `1` is the Lie algebra of the closed subgroup `T`, if `T` has a
system of root groups. -/
theorem mem_adjointWeightSpace_one_iff {x : Module.Dual R (Bialgebra.CotangentSpace R H)} :
    x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ↔
      Derivation.cotangentLinearEquiv (B := R) x ∈ T.definingIdeal.lieSubalgebra (B := R) := by
  rw [D.adjointWeightSpace_one, lieSubalgebra_definingIdeal, LieHom.mem_range, LinearMap.mem_range,
    ← (Derivation.cotangentLinearEquiv (R := R) (B := R)).toEquiv.exists_congr_right]
  simp_rw [LinearEquiv.coe_toEquiv, derivationCompLieHom_apply,
    ← Derivation.cotangentLinearEquiv_dualCotangentMap, EmbeddingLike.apply_eq_iff_eq]

include D in
/-- **The tangent vectors of weight `1` come from the torus.** For a submodule `V` of the
coefficients, the tangent vectors in `V ⊗ 𝔤_1` are the images of the tangent vectors of `T` with
values in `V`. -/
theorem mem_tangentTensor_adjointWeightSpace_one_iff {B : Type*} [CommRing B] [Algebra R B]
    {V : Submodule R B} {x : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    x ∈ Bialgebra.tangentTensor V (Derivation.adjointWeightSpace T.coordinateMap.hom 1) ↔
      ∃ d ∈ Bialgebra.tangentValuedIn R _ V, derivationComp T.coordinateMap.hom d = x := by
  have : Module.Projective R (Bialgebra.CotangentSpace R
      (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :=
    .of_equiv (DiagonalizableGroup.cotangentSpaceEquiv R _)
  rw [D.adjointWeightSpace_one, Bialgebra.tangentTensor_range_dualCotangentMap]
  exact Submodule.mem_map

/-- **Central subgroups lie in the torus.** In a smooth connected group over a field with a system
of root groups for a split maximal torus `T`, every closed central subgroup is contained in `T`. -/
theorem definingIdeal_le_of_isCentral {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {T : SplitMaximalTorus k H r}
    {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P) {I : HopfIdeal k H}
    (hI : I.IsCentral) : T.definingIdeal ≤ I := by
  rw [T.definingIdeal_eq_kerOfSurjective]
  refine BialgHom.kerOfSurjective_le_of_isCentral T.surjective (fun x hx ↦ ?_) hI
  rw [← T.definingIdeal_eq_kerOfSurjective]
  exact D.mem_adjointWeightSpace_one_iff.mp hx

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

/-- The root space of `α_i` is spanned by the image of `1` under `rootSpaceEquiv`. -/
theorem adjointWeightSpace_root_eq_span (i : ι) :
    Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)) =
      Submodule.span R {(D.rootSpaceEquiv i 1 : Module.Dual R (Bialgebra.CotangentSpace R H))} := by
  refine le_antisymm (fun ξ hξ ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (D.rootSpaceEquiv i 1).property)
  obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective ⟨ξ, hξ⟩
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  rw [← Submodule.coe_smul, ← map_smul, smul_eq_mul, mul_one, hc]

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
/-- **After every base change, the nontrivial weights of `T` on `Lie G` are roots of `P`**, if `T`
has a system of root groups. -/
theorem nontrivialAdjointWeights_baseChange_subset_range_root (S : Type u) [CommRing S]
    [Algebra R S] :
    Derivation.nontrivialAdjointWeights (T.baseChange S).coordinateMap.hom ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i) :=
  (Derivation.nontrivialAdjointWeights_baseChange_subset _ _
    (baseChange_coordinateMap_hom_one_tmul S T)).trans D.nontrivialAdjointWeights_subset_range_root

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
/-- **The root datum of a system of root groups over a nonzero ring is finite**, since its roots are
weights of `T` on `Lie G`. Over the zero ring `P` can have infinitely many roots. -/
theorem finite_index [Nontrivial R] : Finite ι :=
  BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge

include D in
/-- **Proper multiples of a root are not weights.** If the root datum `P` of a system of root groups
is reduced, then `n α_i` with `n ≥ 2` is not a weight of `T` on `Lie G`. -/
theorem adjointWeightSpace_ofAdd_root_pow_eq_bot [P.IsReduced] (i : ι) {n : ℕ} (hn : 2 ≤ n) :
    Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i) ^ n) = ⊥ := by
  have : n.AtLeastTwo := ⟨hn⟩
  by_contra h
  have hne : Multiplicative.ofAdd (P.root i) ^ n ≠ 1 := fun h₁ ↦ by
    rw [← ofAdd_nsmul, ofAdd_eq_one, smul_eq_zero_iff_right (by lia)] at h₁
    exact P.ne_zero i h₁
  obtain ⟨j, hj⟩ := D.nontrivialAdjointWeights_subset_range_root
    (Derivation.mem_nontrivialAdjointWeights.mpr ⟨hne, h⟩)
  rw [← ofAdd_nsmul] at hj
  exact P.nsmul_notMem_range_root (n := n) (i := i) ⟨j, Multiplicative.ofAdd.injective hj⟩

end TauCeti.SplitMaximalTorus.RootGroups
