/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
public import TauCeti.LinearAlgebra.RootSystem.IntegralValues
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.FiniteEtale
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Etale
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Lie

/-!
# Homomorphisms that are closed immersions on a split maximal torus

Let `G` be a smooth connected affine group over a field `k` with a system of root groups for a split
maximal torus `T`, for example a split reductive group. Let `φ : G → G'` be a homomorphism of affine
groups whose restriction to `T` is a closed immersion. Then `φ` is a closed immersion, provided that
`k` does not have characteristic two or that no coroot is divisible by two in the cocharacter
lattice of `T`. In the paper of Prasad and Yu the exception is stated as the presence of a normal
subgroup `SO_{2n+1}` in characteristic two; the coroots of the short roots of `SO_{2n+1}` are the
ones that are divisible by two. The comparison of the two conditions is not proved here.

The proof differs from the one of Prasad and Yu, and reads the condition off the bracket
`[e_i, e_{-i}] = dα_i^∨(1)` of opposite root vectors. The kernel of `dφ` is an ideal of `Lie G` that
is stable under `T`, so if it is not zero it meets `Lie T` or contains a multiple `c e_i` of a root
vector. The first is excluded by the assumption on `φ`. In the second case the ideal contains
`c dα_i^∨(1)`, and this vector of `Lie T` is not zero if `α_i^∨` is not divisible by two or `2 ≠ 0`.
So `dφ` is injective, the kernel of `φ` is finite étale and normal, hence central, hence contained
in `T`, and therefore trivial.

Homomorphisms of affine groups are given by homomorphisms of Hopf algebras in the other direction,
and `φ` is a closed immersion exactly when the homomorphism of Hopf algebras is surjective.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.dualCotangentMap_injective`: the differential of `φ` is
  injective, over any commutative ring in which every coroot has a value that is not a zero divisor.
* `TauCeti.SplitMaximalTorus.RootGroups.definingIdeal_le_of_isCentral`: closed central subgroups of
  `G` are contained in `T`.
* `TauCeti.SplitMaximalTorus.RootGroups.surjective_of_surjective_comp_coordinateMap` and
  `TauCeti.SplitMaximalTorus.RootGroups.surjective_iff_surjective_comp_coordinateMap`: the closed
  immersion criterion.

## References

* G. Prasad, J.-K. Yu, *On quasi-reductive group schemes*, J. Algebraic Geom. 15 (2006), 507--549.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat TauCeti.AdditiveGroup

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {ι : Type v} {Y : Type w} [AddCommGroup Y] {r : ℕ}

section Ring

variable {R : Type u} [CommRing R] {H H' : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {f : H' ⟶ H}

/-- **A multiple of a root vector in the kernel of a differential is killed by the coroot.** Let
`φ : G → G'` be a homomorphism whose restriction to `T` is a closed immersion, and suppose that
`dφ(c e_i) = 0` for the root vector `e_i`. Then `⟨χ, α_i^∨⟩ c = 0` for all characters `χ` of `T`.

The kernel of `dφ` is a Lie ideal, so it contains `c [e_i, e_{-i}] = c dα_i^∨(1)`. Since `χ` extends
to a function on `G'`, its derivative `⟨χ, α_i^∨⟩ c` along this vector vanishes. -/
theorem coroot'_smul_eq_zero_of_derivationComp_eq_zero
    (hf : Function.Surjective (f ≫ T.coordinateMap).hom) {i : ι} {A : Type*} [CommRing A]
    [Algebra R A] {c : A}
    (hc : derivationComp (B := A) f.hom
      (c • derivationComp (B := A) (D.rootHom i).hom (gaTangentLinearEquiv.symm 1)) = 0)
    (χ : ULift.{u} (Fin r) →₀ ℤ) : P.coroot' i χ • c = 0 := by
  obtain ⟨h, hh⟩ := hf (MonoidAlgebra.single (.ofAdd χ) 1)
  have hlie : derivationCompLieHom (B := A) f.hom (c • derivationComp (B := A)
      (T.cocharacter P (P.coroot i)) (MultiplicativeGroup.tangentLinearEquiv.symm 1)) = 0 := by
    rw [← D.lie_rootVector_opposite, ← smul_lie, LieHom.map_lie, derivationCompLieHom_apply, hc,
      zero_lie]
  have hcomp : (T.cocharacter P (P.coroot i)).comp f.hom =
      (f ≫ T.coordinateMap).hom.cocharacter (P.toLinearMap.coweightCocharacter (P.coroot i)) := by
    rw [cocharacter_def, BialgHom.cocharacter_comp, _root_.CommHopfAlgCat.hom_comp]
  rw [← derivationCompLieHom_apply, ← _root_.map_smul, ← _root_.map_smul, smul_eq_mul, mul_one,
    ← LieHom.comp_apply, ← derivationCompLieHom_comp, hcomp, derivationCompLieHom_apply] at hlie
  have := BialgHom.algEquivSelf_derivationComp_cocharacter _
    (P.toLinearMap.coweightCocharacter (P.coroot i)) c hh
  rw [hlie, zero_apply, map_zero] at this
  -- `P.coroot' i χ` is by definition the pairing of `χ` with `P.coroot i`.
  exact (this.trans <| congrArg (· • c) <| P.toLinearMap.pairing_coweightCocharacter _ _).symm

include D in
/-- If `φ : G → G'` restricts to a closed immersion on `T` and some value of the coroot `α_i^∨` on
the characters is not a zero divisor in the base ring, then the differential of `φ` is injective on
the weight space of `α_i`. -/
theorem injOn_dualCotangentMap_adjointWeightSpace_root
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (hf : Function.Surjective (f ≫ T.coordinateMap).hom) {i : ι}
    (hi : ∃ χ, (P.coroot' i χ : R) ∈ nonZeroDivisors R) :
    Set.InjOn (Derivation.dualCotangentMap f.hom)
      (Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) := by
  obtain ⟨χ, hχ⟩ := hi
  refine Set.injOn_iff_injective.mpr
    ((injective_iff_map_eq_zero ((Derivation.dualCotangentMap f.hom).domRestrict _)).mpr
      fun x hx ↦ ?_)
  obtain ⟨c, rfl⟩ := (D.rootSpaceEquiv i).surjective x
  suffices c = 0 by rw [this, map_zero]
  rw [LinearMap.domRestrict_apply, coe_rootSpaceEquiv_apply_eq_dualCotangentMap] at hx
  have h := congrArg (Derivation.cotangentLinearEquiv (B := R)) hx
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap,
    Derivation.cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply, map_zero,
    derivationComp_eq_smul, LinearEquiv.apply_symm_apply] at h
  have h' := D.coroot'_smul_eq_zero_of_derivationComp_eq_zero hf h χ
  rw [zsmul_eq_mul] at h'
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hχ).mp h'

include D in
/-- **The infinitesimal criterion.** Let `φ : G → G'` be a homomorphism that restricts to a closed
immersion on `T`, and suppose that every coroot has a value on the characters that is not a zero
divisor in the base ring. Then the differential `Lie G → Lie G'` is injective. -/
theorem dualCotangentMap_injective
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    [Module.Finite R (Bialgebra.CotangentSpace R H')]
    [Module.Projective R (Bialgebra.CotangentSpace R H')]
    (hf : Function.Surjective (f ≫ T.coordinateMap).hom)
    (hP : ∀ i, ∃ χ, (P.coroot' i χ : R) ∈ nonZeroDivisors R) :
    Function.Injective (Derivation.dualCotangentMap f.hom) := by
  refine (f.hom.dualCotangentMap_injective_iff_forall_injOn T.coordinateMap.hom).mpr fun α ↦ ?_
  by_cases hα : α = 1
  · subst hα
    rw [D.adjointWeightSpace_one]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    have := (f ≫ T.coordinateMap).hom.dualCotangentMap_injective_of_surjective hf
      (a₁ := x) (a₂ := y)
    rw [_root_.CommHopfAlgCat.hom_comp, Derivation.dualCotangentMap_comp] at this
    exact congrArg _ (this hxy)
  by_cases hα' : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom
  · obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root hα'
    exact D.injOn_dualCotangentMap_adjointWeightSpace_root hf (hP i)
  · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hα hα']
    exact Set.injOn_singleton _ _

end Ring

section Field

variable {k : Type u} [Field k] {H H' : CommHopfAlgCat.{u} k} [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {f : H' ⟶ H}

include D in
/-- **Central subgroups lie in the torus.** In a smooth connected group with a system of root groups
for a split maximal torus `T`, every closed central subgroup is contained in `T`. -/
theorem definingIdeal_le_of_isCentral {I : HopfIdeal k H} (hI : I.IsCentral) :
    T.definingIdeal ≤ I := by
  refine fun z hz ↦ BialgHom.kerOfSurjective_le_of_isCentral T.surjective (fun x hx ↦ ?_) hI
    ((HopfIdeal.mem_kerOfSurjective _ _).mpr ((T.mem_definingIdeal z).mp hz))
  obtain ⟨y, rfl⟩ := D.adjointWeightSpace_one.le hx
  rw [BialgHom.lieSubalgebra_kerOfSurjective, Derivation.cotangentLinearEquiv_dualCotangentMap,
    ← derivationCompLieHom_apply]
  exact LieHom.mem_range_self _ _

include D in
/-- The field criterion for a target of finite type, in terms of the kernel. -/
private theorem kernelHopfIdeal_eq_augmentation_of_finiteType
    [Algebra.FiniteType k H'] (hf : Function.Surjective (f ≫ T.coordinateMap).hom)
    (hP : (2 : k) ≠ 0 ∨ ∀ i, ¬ ∃ y, (2 : ℤ) • y = P.coroot i) :
    kernelHopfIdeal f = HopfIdeal.augmentation k H := by
  have hinj : Function.Injective (derivationCompLieHom (B := k) f.hom) := by
    have h := D.dualCotangentMap_injective hf fun i ↦
      ((P.exists_intCast_coroot'_ne_zero_iff i).mpr (hP.imp_right (· i))).imp
        fun _ ↦ mem_nonZeroDivisors_of_ne_zero
    intro x y hxy
    let e (K : _root_.CommHopfAlgCat.{u} k) :=
      Derivation.cotangentLinearEquiv (R := k) (A := K) (B := k)
    refine (e H).symm.injective (h ((e H').injective ?_))
    simpa only [e, Derivation.cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply,
      derivationCompLieHom_apply] using hxy
  have := moduleFinite_quotient_kernelHopfIdeal_of_derivationCompLieHom_injective hinj
  have hetale := (algebraEtale_quotient_kernelHopfIdeal_iff f).mpr hinj
  have : IsReduced (H ⧸ (kernelHopfIdeal f).toIdeal) :=
    Algebra.FormallyUnramified.isReduced_of_field k _
  have hcentral : (kernelHopfIdeal f).IsCentral :=
    (isNormal_kernelHopfIdeal f).isCentral_of_finite_of_isReduced_of_connectedSpace
  have hle := D.definingIdeal_le_of_isCentral hcentral
  have haug := kernelHopfIdeal_eq_augmentation_of_surjective _ hf
  rw [kernelHopfIdeal_comp, ← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff
    T.coordinateMap.hom T.surjective, HopfIdeal.comapOfSurjective_map,
    HopfIdeal.comapOfSurjective_augmentation, sup_eq_left.mpr] at haug
  · exact haug
  · exact fun z hz ↦ hle ((T.mem_definingIdeal z).mpr ((HopfIdeal.mem_kerOfSurjective _ _).mp hz))

include D in
/-- **The closed immersion criterion over a field.** Let `G` be a smooth connected affine group over
a field `k` with a system of root groups for a split maximal torus `T`, and let `φ : G → G'` be a
homomorphism to an affine group whose restriction to `T` is a closed immersion. If `k` has
characteristic different from two, or if no coroot is divisible by two in the cocharacter lattice,
then `φ` is a closed immersion.

The condition on the coroots cannot be dropped: in characteristic two the Frobenius of `SL₂` factors
through an isogeny `PGL₂ → SL₂` that is a closed immersion on the maximal torus. -/
theorem surjective_of_surjective_comp_coordinateMap
    (hf : Function.Surjective (f ≫ T.coordinateMap).hom)
    (hP : (2 : k) ≠ 0 ∨ ∀ i, ¬ ∃ y, (2 : ℤ) • y = P.coroot i) :
    Function.Surjective f.hom := by
  have : Algebra.FiniteType k (image f) :=
    _root_.CommHopfAlgCat.finiteType_of_injective _ (imageι_injective f)
  have hs : Function.Surjective (imageι f ≫ T.coordinateMap).hom := by
    refine Function.Surjective.of_comp (g := (mkImage f).hom) ?_
    rwa [← BialgHom.coe_comp, ← _root_.CommHopfAlgCat.hom_comp, ← Category.assoc,
      mkImage_comp_imageι]
  have := (imageι f).surjective_of_kernelHopfIdeal_eq_augmentation
    (D.kernelHopfIdeal_eq_augmentation_of_finiteType hs hP)
  rw [← mkImage_comp_imageι f, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact this.comp (mkImage_surjective f)

include D in
/-- The closed immersion criterion as an equivalence: under the assumptions of
`surjective_of_surjective_comp_coordinateMap`, a homomorphism of affine groups out of `G` is a
closed immersion exactly when its restriction to `T` is one. -/
theorem surjective_iff_surjective_comp_coordinateMap
    (hP : (2 : k) ≠ 0 ∨ ∀ i, ¬ ∃ y, (2 : ℤ) • y = P.coroot i) :
    Function.Surjective f.hom ↔ Function.Surjective (f ≫ T.coordinateMap).hom :=
  ⟨fun h ↦ by
    rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
    exact T.surjective.comp h, fun h ↦ D.surjective_of_surjective_comp_coordinateMap h hP⟩

end Field

end TauCeti.SplitMaximalTorus.RootGroups
