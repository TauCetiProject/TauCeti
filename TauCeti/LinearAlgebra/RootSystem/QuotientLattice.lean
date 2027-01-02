/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Hom
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.LinearAlgebra.RootSystem.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# The root pairing on a quotient of the weight lattice

Let `P` be a root pairing on `M` and `N` with finitely many roots, where `M` has no additive
torsion, and let `f : M → M'` be a surjective linear map onto a reflexive module whose kernel is
killed by every coroot. Then the images under `f` of the roots of `P`, and the coroots of `P` as
linear forms on `M'`, form a root pairing on `M'` and its dual. The roots and coroots pair as those
of `P`, and `f` is a morphism from `P` to the new root pairing. This is the counterpart of
`RootPairing.comapWeight`, which restricts the weights to a submodule.

If the kernel of `f` is the submodule `P.corootKer` of all weights killed by every coroot, then no
nonzero element of `M'` is killed by every coroot. For the root datum of a split reductive group `G`
this gives the root datum of its derived subgroup, because `P.corootKer` consists of the characters
of `G`; see `TauCeti.SplitMaximalTorus.RootGroups.derivedRootGroups`.

## Main definitions

* `RootPairing.mapWeight`: the root pairing on `M'` and its dual.
* `RootPairing.mapWeightHom`: the morphism from `P` given by `f`.

## Main results

* `RootPairing.mapWeight_pairing`: the pairings of roots with coroots are those of `P`.
* `RootPairing.corootKer_mapWeight`: the weights in `M'` killed by every coroot are the images of
  those in `M`, and by `RootPairing.corootKer_mapWeight_eq_bot_iff` only `0` is killed exactly when
  the kernel of `f` is `P.corootKer`.
* `RootPairing.isReduced_mapWeight`: if `P` is reduced, then so is the new root pairing.
* `RootPairing.exists_surjective_ker_eq_corootKer`: over a principal ideal domain there is a map
  with kernel `P.corootKer` onto a free module of finite rank.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXI, 6.5.
* J. S. Milne, *Algebraic Groups* (2017), §19.d and §21.
-/

section Coroot

open Function Module

namespace RootPairing

variable {ι R M N M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] (P : RootPairing ι R M N) (f : M →ₗ[R] M')
  (hf : Surjective f) (h : LinearMap.ker f ≤ P.corootKer)

/-- The coroot of `i` as a linear form on the target of `f`. -/
private noncomputable def mapCoroot (i : ι) : Dual R M' :=
  (LinearMap.ker f).liftQ (P.coroot' i) (h.trans fun _ hx ↦ mem_corootKer.mp hx i) ∘ₗ
    (f.quotKerEquivOfSurjective hf).symm

private theorem mapCoroot_apply (i : ι) (x : M) :
    P.mapCoroot f hf h i (f x) = P.coroot' i x := by
  have hx : (f.quotKerEquivOfSurjective hf).symm (f x) = (LinearMap.ker f).mkQ x := by
    rw [LinearEquiv.symm_apply_eq]
    simp
  simp [mapCoroot, hx]

private theorem mapCoroot_injective : Injective (P.mapCoroot f hf h) := fun i j hij ↦
  P.coroot.injective <| (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective <|
    LinearMap.ext fun x ↦ by
      have := LinearMap.congr_fun hij (f x)
      rwa [mapCoroot_apply, mapCoroot_apply] at this

end RootPairing

end Coroot

public section

open Function Module

namespace RootPairing

variable {ι R M N M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [Finite ι]

/-- A linear map whose kernel is killed by every coroot is injective on the roots. -/
theorem injective_comp_root_of_ker_le_corootKer [HasUniqueDiv M] (P : RootPairing ι R M N)
    {f : M →ₗ[R] M'} (h : LinearMap.ker f ≤ P.corootKer) : Injective (f ∘ P.root) := fun i j hij ↦
  P.root.injective <| sub_eq_zero.mp <| Submodule.disjoint_def.mp P.disjoint_rootSpan_corootKer _
    (sub_mem (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩))
    (h (by simpa [sub_eq_zero] using hij))

/-- **The weights modulo those killed by every coroot form a free module of finite rank** over a
principal ideal domain `R`: there is a surjective linear map from the weights to some `Rˢ` whose
kernel is `P.corootKer`. -/
theorem exists_surjective_ker_eq_corootKer [IsDomain R] [IsPrincipalIdealRing R]
    (P : RootPairing ι R M N) :
    ∃ (s : ℕ) (f : M →ₗ[R] (Fin s →₀ R)), Surjective f ∧ LinearMap.ker f = P.corootKer := by
  -- The values of the coroots embed the quotient in `ι → R`.
  let L : M →ₗ[R] (ι → R) := LinearMap.pi P.coroot'
  obtain ⟨s, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun R ι) (LinearMap.range L)
  refine ⟨s, b.repr.toLinearMap ∘ₗ L.rangeRestrict,
    b.repr.surjective.comp L.surjective_rangeRestrict, ?_⟩
  rw [LinearEquiv.ker_comp, LinearMap.ker_rangeRestrict, LinearMap.ker_pi, corootKer_def]

variable [HasUniqueDiv M] [IsReflexive R M']

/-- Let `P` have finitely many roots, and let `f : M → M'` be a surjective linear map onto a
reflexive module whose kernel is killed by every coroot, where `M` has no additive torsion. This is
the root pairing on `M'` and its dual whose roots are the images of the roots of `P`, and whose
coroots are the linear forms on `M'` that the coroots of `P` induce. -/
noncomputable def mapWeight (P : RootPairing ι R M N) (f : M →ₗ[R] M') (hf : Surjective f)
    (h : LinearMap.ker f ≤ P.corootKer) : RootPairing ι R M' (Dual R M') where
  toLinearMap := Dual.eval R M'
  root := ⟨f ∘ P.root, P.injective_comp_root_of_ker_le_corootKer h⟩
  coroot := ⟨P.mapCoroot f hf h, P.mapCoroot_injective f hf h⟩
  root_coroot_two i := by simp [mapCoroot_apply]
  reflectionPerm := P.reflectionPerm
  reflectionPerm_root i j := by simp [mapCoroot_apply, reflection_apply]
  reflectionPerm_coroot i j := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    simp [mapCoroot_apply, coreflection_apply]

variable (P : RootPairing ι R M N) (f : M →ₗ[R] M') (hf : Surjective f)
  (h : LinearMap.ker f ≤ P.corootKer)

@[simp]
theorem mapWeight_toLinearMap : (P.mapWeight f hf h).toLinearMap = Dual.eval R M' :=
  (rfl)

@[simp]
theorem mapWeight_root (i : ι) : (P.mapWeight f hf h).root i = f (P.root i) :=
  (rfl)

/-- The coroots of the root pairing on `M'` take the values of the coroots of `P`. -/
@[simp]
theorem mapWeight_coroot_apply (i : ι) (x : M) :
    (P.mapWeight f hf h).coroot i (f x) = P.coroot' i x :=
  P.mapCoroot_apply f hf h i x

@[simp]
theorem mapWeight_reflectionPerm : (P.mapWeight f hf h).reflectionPerm = P.reflectionPerm :=
  (rfl)

/-- The map `f` as a morphism of root pairings, from `P` to the one on `M'`. On coweights it sends a
linear form on `M'` to the coweight that represents its composite with `f`. -/
noncomputable def mapWeightHom : P.Hom (P.mapWeight f hf h) where
  weightMap := f
  coweightMap := P.flip.toPerfPair.symm.toLinearMap ∘ₗ f.dualMap
  indexEquiv := .refl ι
  weight_coweight_transpose := by ext; simp
  root_weightMap := by ext; simp
  coroot_coweightMap := by
    ext i
    simp only [comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Equiv.refl_symm,
      Equiv.coe_refl, id_eq, LinearEquiv.symm_apply_eq]
    ext x
    simp

@[simp]
theorem mapWeightHom_weightMap : (P.mapWeightHom f hf h).weightMap = f :=
  (rfl)

@[simp]
theorem mapWeightHom_coweightMap : (P.mapWeightHom f hf h).coweightMap =
    P.flip.toPerfPair.symm.toLinearMap ∘ₗ f.dualMap :=
  (rfl)

@[simp]
theorem mapWeightHom_indexEquiv : (P.mapWeightHom f hf h).indexEquiv = .refl ι :=
  (rfl)

/-- The roots and coroots of the root pairing on `M'` pair as those of `P`. -/
@[simp]
theorem mapWeight_pairing (i j : ι) : (P.mapWeight f hf h).pairing i j = P.pairing i j := by
  simpa only [mapWeightHom_indexEquiv, Equiv.refl_apply] using
    (P.mapWeightHom f hf h).pairing (i := i) (j := j)

/-- The weights in `M'` killed by every coroot are the images of those in `M`. -/
@[simp]
theorem corootKer_mapWeight : (P.mapWeight f hf h).corootKer = P.corootKer.map f := by
  rw [← (P.mapWeightHom f hf h).comap_corootKer, mapWeightHom_weightMap,
    Submodule.map_comap_eq_of_surjective hf]

/-- The coroots have no common kernel in `M'` exactly when `f` kills all weights that are killed by
every coroot. -/
theorem corootKer_mapWeight_eq_bot_iff :
    (P.mapWeight f hf h).corootKer = ⊥ ↔ LinearMap.ker f = P.corootKer := by
  rw [corootKer_mapWeight, Submodule.eq_bot_iff, le_antisymm_iff, and_iff_right h]
  simp [IsMemLE.le_iff_mem_imp_mem]

/-- If the pairings of `P` lie in a coefficient ring `S`, then so do those of the root pairing on
`M'`. -/
instance isValuedIn_mapWeight (S : Type*) [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.mapWeight f hf h).IsValuedIn S :=
  (P.mapWeightHom f hf h).isValuedIn S

@[simp]
theorem mapWeight_pairingIn (S : Type*) [CommRing S] [Algebra S R] [P.IsValuedIn S] (i j : ι) :
    (P.mapWeight f hf h).pairingIn S i j = P.pairingIn S i j := by
  simpa only [mapWeightHom_indexEquiv, Equiv.refl_apply] using
    (P.mapWeightHom f hf h).pairingIn_indexEquiv S i j

/-- If `P` is reduced, then so is the root pairing on `M'`. -/
instance isReduced_mapWeight [P.IsReduced] : (P.mapWeight f hf h).IsReduced := by
  refine ⟨fun i j hij ↦ ?_⟩
  -- A relation between the two images is one between the roots, because the kernel of `f` meets the
  -- span of the roots trivially.
  have hdep : ¬ LinearIndependent R ![P.root i, P.root j] := fun hli ↦ hij <|
    LinearIndependent.pair_iff.mpr fun s t hst ↦ LinearIndependent.pair_iff.mp hli s t <|
      Submodule.disjoint_def.mp P.disjoint_rootSpan_corootKer _
        (add_mem (Submodule.smul_mem _ s (Submodule.subset_span ⟨i, rfl⟩))
          (Submodule.smul_mem _ t (Submodule.subset_span ⟨j, rfl⟩)))
        (h (by simpa using hst))
  simpa using (IsReduced.eq_or_eq_neg i j hdep).imp (congrArg f) (congrArg f)

end RootPairing
