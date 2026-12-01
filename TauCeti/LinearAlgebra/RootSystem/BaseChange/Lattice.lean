/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Restrict
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Hom
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
public import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# Dual isogeny lattices and lattice-preserving automorphisms of root pairings

For a root pairing `P` over a faithful `R`-algebra `S` and an `R`-submodule pair `(X₀, Y₀)`,
`P.latticeAut X₀ Y₀ : Subgroup P.Aut` consists of the automorphisms stabilizing `X₀` under
`weightEquiv` and `Y₀` under `coweightEquiv.symm`. When `(X₀, Y₀)` is a dual `R`-lattice pair
(`P.IsDualLatticePair X₀ Y₀`), `P` restricts to `hXY.restrict : RootPairing ι R X₀ Y₀`
(generalizing Mathlib's `RootPairing.restrictScalars'` in
`Mathlib/LinearAlgebra/RootSystem/BaseChange.lean` from subfields to dual lattices over a faithful
subring), with `P.weylGroup ≤ P.latticeAut X₀ Y₀` and
`hXY.restrictAutHom : P.latticeAut X₀ Y₀ →* hXY.restrict.Aut`. When `Y₀` is finite free over `R`
and `X₀`, `Y₀` satisfy `IsBaseChange S`, extension and restriction are mutually inverse
(`hXY.autMulEquiv hX hY : hXY.restrict.Aut ≃* P.latticeAut X₀ Y₀`).

## Main definitions

* `RootPairing.latticeAut`, `IsDualLatticePair`, and `IsDualLatticePair.restrict`:
  lattice-preserving automorphisms, dual `R`-lattice pairs, and the restricted `R`-root pairing.
* `RootPairing.IsDualLatticePair.restrictAutHom`, `baseChangeEquiv`, `extendAutHom`,
  `autMulEquiv`, `weylGroupMulEquiv`, and `autMulEquivOfIsFullLattice`:
  restriction/extension of automorphisms, `hXY.restrict.Aut ≃* P.latticeAut X₀ Y₀`, and
  `hXY.restrict.weylGroup ≃* P.weylGroup`.
* `RootPairing.unitTmulRootPairingEquiv` and `RootPairing.autMulEquivLatticeAutBaseChange`:
  comparison of `D` with the unit-tensor lattices `1 ⊗ X` and `1 ⊗ Y` in `D.baseChange S`.

## Main results

* `RootPairing.mem_latticeAut_iff`, `RootPairing.mem_latticeAut_iff_forall`, and
  `RootPairing.IsDualLatticePair.weylGroup_le_latticeAut`: characterizations of `latticeAut` and
  invariance of dual lattices under `P.weylGroup`.
* `RootPairing.IsDualLatticePair.restrictAutHom_injective`,
  `RootPairing.IsDualLatticePair.weylGroup_subgroupOf_map_restrictAutHom`,
  `RootPairing.IsDualLatticePair.restrictAutHom_mem_weylGroup_iff`, and
  `RootPairing.IsDualLatticePair.extendAutHom_mem_weylGroup_iff`: injectivity, image, and
  membership reflection for the Weyl group under lattice restriction and extension.
* `RootPairing.IsDualLatticePair.restrictAutHom_extendAutHom` and `extendAutHom_restrictAutHom`:
  scalar extension and restriction of automorphisms are mutually inverse.
* `RootPairing.isDualLatticePair_range_mk_one` and `RootPairing.range_autBaseChangeHom`: the
  unit-tensor lattices in `D.baseChange S` form a dual lattice pair whose stabilizer is the exact
  range of `D.autBaseChangeHom S`.

## References

* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §§6.1, 6.7,
  and 7.4.
* J. S. Milne, *Algebraic Groups*, Cambridge Studies in Advanced Mathematics 170, Appendix C,
  C.43 and C.51.
-/

public section

open Function Module Set TensorProduct

namespace RootPairing

section LatticeAut

variable {ι R S M N : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module S M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]

open Pointwise in
/-- **The lattice-preserving automorphism subgroup** for `X₀ ≤ M`, `Y₀ ≤ N`: automorphisms
`g : P.Aut` with `g.weightEquiv '' X₀ = X₀` and `g.coweightEquiv.symm '' Y₀ = Y₀`, i.e. the
intersection of the preimages of the setwise stabilizers of `X₀` and `Y₀`. -/
noncomputable def latticeAut (P : RootPairing ι S M N)
    (X₀ : Submodule R M) (Y₀ : Submodule R N) : Subgroup P.Aut :=
  (MulAction.stabilizer (M ≃ₗ[S] M) (X₀ : Set M)).comap (Equiv.weightHom P) ⊓
    (MulAction.stabilizer (N ≃ₗ[S] N) (Y₀ : Set N)).comap (Equiv.forwardCoweightHom P)

variable {P : RootPairing ι S M N} {X₀ : Submodule R M} {Y₀ : Submodule R N}

/-- An automorphism belongs to `P.latticeAut X₀ Y₀` iff its forward weight and coweight maps
carry `X₀` and `Y₀` onto themselves. -/
@[simp] theorem mem_latticeAut_iff {g : P.Aut} :
    g ∈ P.latticeAut X₀ Y₀ ↔
      g.weightEquiv '' (X₀ : Set M) = X₀ ∧ g.coweightEquiv.symm '' (Y₀ : Set N) = Y₀ := by
  open Pointwise in
  simp only [latticeAut, Subgroup.mem_inf, Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
    ← Set.image_smul, Equiv.weightHom_apply, Equiv.forwardCoweightHom_apply, LinearEquiv.smul_def]

/-- Elementwise characterization of membership in `P.latticeAut X₀ Y₀`. -/
theorem mem_latticeAut_iff_forall {g : P.Aut} :
    g ∈ P.latticeAut X₀ Y₀ ↔
      (∀ x, g.weightEquiv x ∈ X₀ ↔ x ∈ X₀) ∧ (∀ y, g.coweightEquiv.symm y ∈ Y₀ ↔ y ∈ Y₀) := by
  rw [mem_latticeAut_iff, ← Set.eq_preimage_iff_image_eq g.weightEquiv.bijective,
    ← Set.eq_preimage_iff_image_eq g.coweightEquiv.symm.bijective, Set.ext_iff, Set.ext_iff]
  exact and_congr (forall_congr' fun _ ↦ iff_comm) (forall_congr' fun _ ↦ iff_comm)

/-- A lattice-preserving automorphism preserves `X₀` under `weightEquiv`. -/
theorem weightEquiv_mem_iff_of_mem_latticeAut {g : P.Aut} (hg : g ∈ P.latticeAut X₀ Y₀)
    (x : M) : g.weightEquiv x ∈ X₀ ↔ x ∈ X₀ := (mem_latticeAut_iff_forall.mp hg).left x

/-- A lattice-preserving automorphism preserves `X₀` under `weightEquiv.symm`. -/
theorem weightEquiv_symm_mem_iff_of_mem_latticeAut {g : P.Aut} (hg : g ∈ P.latticeAut X₀ Y₀)
    (x : M) : g.weightEquiv.symm x ∈ X₀ ↔ x ∈ X₀ := by
  simpa using (weightEquiv_mem_iff_of_mem_latticeAut hg (g.weightEquiv.symm x)).symm

/-- A lattice-preserving automorphism preserves `Y₀` under `coweightEquiv.symm`. -/
theorem coweightEquiv_symm_mem_iff_of_mem_latticeAut {g : P.Aut} (hg : g ∈ P.latticeAut X₀ Y₀)
    (y : N) : g.coweightEquiv.symm y ∈ Y₀ ↔ y ∈ Y₀ := (mem_latticeAut_iff_forall.mp hg).right y

/-- A lattice-preserving automorphism preserves `Y₀` under the contravariant map `coweightEquiv`,
the inverse of `coweightEquiv.symm`. -/
theorem coweightEquiv_mem_iff_of_mem_latticeAut {g : P.Aut} (hg : g ∈ P.latticeAut X₀ Y₀)
    (y : N) : g.coweightEquiv y ∈ Y₀ ↔ y ∈ Y₀ := by
  simpa using (coweightEquiv_symm_mem_iff_of_mem_latticeAut hg (g.coweightEquiv y)).symm

/-- `Equiv.autFlip` carries `P.latticeAut X₀ Y₀` onto `P.flip.latticeAut Y₀ X₀`. -/
theorem autFlip_mem_latticeAut_iff {g : P.Aut} :
    Equiv.autFlip P g ∈ P.flip.latticeAut Y₀ X₀ ↔ g ∈ P.latticeAut X₀ Y₀ := by
  simp only [mem_latticeAut_iff, Equiv.weightEquiv_autFlip, Equiv.coweightEquiv_autFlip,
    LinearEquiv.symm_symm, and_comm]

private theorem mem_latticeAut_of_comp {X' Y' : Type*} {g : P.Aut} {fX : X' → M} {fY : Y' → N}
    {eX : X' → X'} {eY : Y' → Y'} (hX : (X₀ : Set M) = range fX) (hY : (Y₀ : Set N) = range fY)
    (heX : Surjective eX) (heY : Surjective eY) (hcompX : ∀ x, g.weightEquiv (fX x) = fX (eX x))
    (hcompY : ∀ y, g.coweightEquiv.symm (fY y) = fY (eY y)) : g ∈ P.latticeAut X₀ Y₀ := by
  rw [mem_latticeAut_iff, hX, hY, ← range_comp, ← range_comp]
  exact ⟨(congrArg range (funext hcompX)).trans (heX.range_comp fX),
    (congrArg range (funext hcompY)).trans (heY.range_comp fY)⟩

end LatticeAut

section DualLatticePair

variable {ι R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
  [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- **`(X₀, Y₀)` is a pair of dual `R`-lattices for `P`** when `X₀` contains all roots of `P`,
`Y₀` contains all coroots of `P`, the ambient pairing takes values in `algebraMap R S` on
`X₀ × Y₀`, and the restricted `R`-bilinear map on `X₀ × Y₀` is a perfect `R`-pairing. -/
structure IsDualLatticePair (P : RootPairing ι S M N)
    (X₀ : Submodule R M) (Y₀ : Submodule R N) : Prop where
  /-- Every root of `P` lies in `X₀`. -/
  range_root_subset : range P.root ⊆ X₀
  /-- Every coroot of `P` lies in `Y₀`. -/
  range_coroot_subset : range P.coroot ⊆ Y₀
  /-- The pairing of `P` on `X₀ × Y₀` takes values in the image of `algebraMap R S`. -/
  pairing_mem_range : ∀ x ∈ X₀, ∀ y ∈ Y₀, P.toLinearMap x y ∈ (algebraMap R S).range
  /-- The restricted `R`-bilinear pairing on `X₀ × Y₀` is a perfect `R`-pairing. -/
  isPerfPair :
    (LinearMap.restrictScalarsRange₂ X₀.subtype Y₀.subtype (Algebra.linearMap R S)
      (FaithfulSMul.algebraMap_injective R S) P.toLinearMap
      fun x y ↦ pairing_mem_range x x.property y y.property).IsPerfPair

namespace IsDualLatticePair

variable {P : RootPairing ι S M N} {X₀ : Submodule R M} {Y₀ : Submodule R N}
  (hXY : P.IsDualLatticePair X₀ Y₀)

include hXY in
/-- Every root of `P` belongs to `X₀`. -/
theorem root_mem (i : ι) : P.root i ∈ X₀ := hXY.range_root_subset (mem_range_self i)

include hXY in
/-- Every coroot of `P` belongs to `Y₀`. -/
theorem coroot_mem (i : ι) : P.coroot i ∈ Y₀ := hXY.range_coroot_subset (mem_range_self i)

include hXY in
/-- Swapping `X₀` and `Y₀` gives a dual lattice pair for `P.flip`. -/
theorem flip : P.flip.IsDualLatticePair Y₀ X₀ where
  range_root_subset := hXY.range_coroot_subset
  range_coroot_subset := hXY.range_root_subset
  pairing_mem_range y hy x hx := hXY.pairing_mem_range x hx y hy
  isPerfPair := by
    convert hXY.isPerfPair.flip; ext y x; apply FaithfulSMul.algebraMap_injective R S
    rw [LinearMap.flip_apply, ← Algebra.linearMap_apply, ← Algebra.linearMap_apply]
    exact (LinearMap.restrictScalarsRange₂_apply _ _ _ _ _ _ y x).trans
      (LinearMap.restrictScalarsRange₂_apply _ _ _ _ _ _ x y).symm

/-- **Restriction of a root pairing to dual `R`-sublattices `(X₀, Y₀)`.** Generalizes Mathlib's
`RootPairing.restrictScalars'` (`Mathlib/LinearAlgebra/RootSystem/BaseChange.lean`) from subfields
to dual lattices over a faithful subring. -/
noncomputable def restrict : RootPairing ι R X₀ Y₀ :=
  let B := LinearMap.restrictScalarsRange₂ X₀.subtype Y₀.subtype (Algebra.linearMap R S)
    (FaithfulSMul.algebraMap_injective R S) P.toLinearMap
    fun x y ↦ hXY.pairing_mem_range x x.property y y.property
  have hB (x : X₀) (y : Y₀) : algebraMap R S (B x y) = P.toLinearMap x y := by
    rw [← Algebra.linearMap_apply]
    exact LinearMap.restrictScalarsRange₂_apply _ _ _ _ _ _ x y
  { toLinearMap := B
    isPerfPair_toLinearMap := hXY.isPerfPair
    root := ⟨fun i ↦ ⟨P.root i, hXY.root_mem i⟩,
      fun _ _ h ↦ P.root.injective (congrArg Subtype.val h)⟩
    coroot := ⟨fun i ↦ ⟨P.coroot i, hXY.coroot_mem i⟩,
      fun _ _ h ↦ P.coroot.injective (congrArg Subtype.val h)⟩
    root_coroot_two i := FaithfulSMul.algebraMap_injective R S <|
      (hB _ _).trans <| (P.root_coroot_two i).trans (map_ofNat (algebraMap R S) 2).symm
    reflectionPerm := P.reflectionPerm
    reflectionPerm_root i j := Subtype.ext <| by
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower]
      rw [← algebraMap_smul S, hB]; exact P.reflectionPerm_root i j
    reflectionPerm_coroot i j := Subtype.ext <| by
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower]
      rw [← algebraMap_smul S, hB]; exact P.reflectionPerm_coroot i j }

/-- Coercing a restricted root back to `M` recovers the ambient root. -/
@[simp] theorem restrict_coe_root (i : ι) : (hXY.restrict.root i : M) = P.root i := (rfl)

/-- Coercing a restricted coroot back to `N` recovers the ambient coroot. -/
@[simp] theorem restrict_coe_coroot (i : ι) : (hXY.restrict.coroot i : N) = P.coroot i := (rfl)

/-- The restricted pairing agrees with the ambient pairing after `algebraMap R S`. -/
@[simp] theorem algebraMap_restrict_toLinearMap (x : X₀) (y : Y₀) :
    algebraMap R S (hXY.restrict.toLinearMap x y) = P.toLinearMap x y := by
  rw [← Algebra.linearMap_apply]
  exact LinearMap.restrictScalarsRange₂_apply _ _ _ _ _ _ x y

/-- The root-coroot pairings of `hXY.restrict` map to those of `P` under `algebraMap R S`. -/
@[simp] theorem algebraMap_restrict_pairing (i j : ι) :
    algebraMap R S (hXY.restrict.pairing i j) = P.pairing i j := by
  rw [← hXY.restrict.root_coroot_eq_pairing, hXY.algebraMap_restrict_toLinearMap,
    hXY.restrict_coe_root, hXY.restrict_coe_coroot, P.root_coroot_eq_pairing]

/-- Lattice restriction leaves `reflectionPerm` unchanged. -/
@[simp] theorem restrict_reflectionPerm : hXY.restrict.reflectionPerm = P.reflectionPerm := (rfl)

/-- Evaluating a restricted coroot functional and mapping to `S` agrees with `P.coroot'`. -/
theorem algebraMap_restrict_coroot' (i : ι) (x : X₀) :
    algebraMap R S (hXY.restrict.coroot' i x) = P.coroot' i x := by simp [coroot']

/-- Evaluating a restricted root functional and mapping to `S` agrees with `P.root'`. -/
theorem algebraMap_restrict_root' (i : ι) (y : Y₀) :
    algebraMap R S (hXY.restrict.root' i y) = P.root' i y := by simp [root']

/-- Restricted reflections act as restrictions of the ambient reflections. -/
@[simp] theorem restrict_coe_reflection (i : ι) (x : X₀) :
    (hXY.restrict.reflection i x : M) = P.reflection i x := by
  simp [reflection_apply, ← algebraMap_smul S]

/-- Restricted coreflections act as restrictions of the ambient coreflections. -/
@[simp] theorem restrict_coe_coreflection (i : ι) (y : Y₀) :
    (hXY.restrict.coreflection i y : N) = P.coreflection i y := by
  simp [coreflection_apply, ← algebraMap_smul S]

/-- If `P` takes values in `T` along a scalar tower `T → R → S`, then so does `hXY.restrict`. -/
instance isValuedIn_restrict (T : Type*) [CommRing T] [Algebra T R] [Algebra T S]
    [IsScalarTower T R S] [P.IsValuedIn T] : hXY.restrict.IsValuedIn T where
  exists_value i j := let ⟨t, ht⟩ := P.exists_value (S := T) i j
    ⟨t, FaithfulSMul.algebraMap_injective R S <| by
      rw [← IsScalarTower.algebraMap_apply T R S, ht, hXY.algebraMap_restrict_pairing]⟩

/-- Restriction preserves `T`-valued pairings (in particular Cartan integers when `T = ℤ`). -/
@[simp] theorem restrict_pairingIn (T : Type*) [CommRing T] [Algebra T R] [Algebra T S]
    [IsScalarTower T R S] [FaithfulSMul T S] [P.IsValuedIn T] (i j : ι) :
    hXY.restrict.pairingIn T i j = P.pairingIn T i j := FaithfulSMul.algebraMap_injective T S <| by
  rw [algebraMap_pairingIn, IsScalarTower.algebraMap_apply T R S, algebraMap_pairingIn,
    hXY.algebraMap_restrict_pairing]

/-- Restriction of a reduced root pairing along a faithful algebra is reduced. -/
instance isReduced_restrict [P.IsReduced] : hXY.restrict.IsReduced where
  eq_or_eq_neg i j h := (IsReduced.eq_or_eq_neg (P := P) i j fun hli ↦ h <| by
    have hcomp : ![P.root i, P.root j] =
        X₀.subtype ∘ ![hXY.restrict.root i, hXY.restrict.root j] := by ext k; fin_cases k <;> rfl
    exact (hcomp ▸ hli.restrict_scalars' R).of_comp).imp Subtype.ext Subtype.ext

include hXY in
/-- Every root reflection of `P` stabilizes both lattices of a dual lattice pair. -/
theorem reflection_mem_latticeAut (i : ι) : Equiv.reflection P i ∈ P.latticeAut X₀ Y₀ :=
  mem_latticeAut_of_comp Subtype.range_coe.symm Subtype.range_coe.symm
    (hXY.restrict.reflection i).surjective (hXY.restrict.coreflection i).surjective
    (fun x ↦ by rw [Equiv.reflection_weightEquiv]; exact (hXY.restrict_coe_reflection i x).symm)
    fun y ↦ by
      rw [← Equiv.forwardCoweightHom_apply, Equiv.forwardCoweightHom_reflection]
      exact (hXY.restrict_coe_coreflection i y).symm

include hXY in
/-- **The Weyl group of `P` is contained in `P.latticeAut X₀ Y₀`.** -/
theorem weylGroup_le_latticeAut : P.weylGroup ≤ P.latticeAut X₀ Y₀ :=
  (Subgroup.closure_le _).mpr <| range_subset_iff.mpr hXY.reflection_mem_latticeAut

/-- **Restriction of lattice-preserving automorphisms**, as a group homomorphism
`P.latticeAut X₀ Y₀ →* hXY.restrict.Aut`. -/
noncomputable def restrictAutHom : P.latticeAut X₀ Y₀ →* hXY.restrict.Aut where
  toFun g :=
    have hX : X₀.map (((g : P.Aut).weightEquiv.restrictScalars R) : M →ₗ[R] M) = X₀ :=
      SetLike.coe_injective (by simpa using (mem_latticeAut_iff.mp g.property).left)
    have hY : Y₀.map (((g : P.Aut).coweightEquiv.restrictScalars R) : N →ₗ[R] N) = Y₀ :=
      SetLike.coe_injective (by
        simpa [Submodule.map_coe, Set.image_image] using congrArg
          (fun s ↦ (g : P.Aut).coweightEquiv '' s) (mem_latticeAut_iff.mp g.property).right.symm)
    let eX : X₀ ≃ₗ[R] X₀ := ((g : P.Aut).weightEquiv.restrictScalars R).ofSubmodules X₀ X₀ hX
    let eY : Y₀ ≃ₗ[R] Y₀ := ((g : P.Aut).coweightEquiv.restrictScalars R).ofSubmodules Y₀ Y₀ hY
    { weightMap := eX.toLinearMap
      coweightMap := eY.toLinearMap
      indexEquiv := (g : P.Aut).indexEquiv
      weight_coweight_transpose := by
        ext y x; apply FaithfulSMul.algebraMap_injective R S
        simpa [eX, eY] using (g : P.Aut).toLinearMap_weightEquiv (x : M) (y : N)
      root_weightMap := by ext i; simpa [eX] using (g : P.Aut).root_weightMap_apply P P i
      coroot_coweightMap := by ext i; simpa [eY] using (g : P.Aut).coroot_coweightMap_apply P P i
      bijective_weightMap := eX.bijective
      bijective_coweightMap := eY.bijective }
  map_one' := Equiv.weightHom_injective _ <| LinearEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.weightHom_injective _ <| LinearEquiv.ext fun _ ↦ rfl

/-- Coercing the restricted weight SMul back to `M` agrees with the ambient SMul. -/
@[simp] theorem coe_restrictAutHom_smul (g : P.latticeAut X₀ Y₀) (x : X₀) :
    ((hXY.restrictAutHom g • x : X₀) : M) = (g : P.Aut) • (x : M) := (rfl)

/-- Coercing the restricted contravariant coweight map back to `N` agrees with the ambient
coweight map. -/
@[simp] theorem coe_restrictAutHom_coweightMap (g : P.latticeAut X₀ Y₀) (y : Y₀) :
    ((hXY.restrictAutHom g).coweightMap y : N) = (g : P.Aut).coweightMap y := (rfl)

/-- Coercing the restricted forward coweight action back to `N` agrees with the ambient forward
coweight action. -/
@[simp] theorem coe_restrictAutHom_coweightEquiv_symm (g : P.latticeAut X₀ Y₀) (y : Y₀) :
    ((hXY.restrictAutHom g).coweightEquiv.symm y : N) = (g : P.Aut).coweightEquiv.symm y :=
  (g : P.Aut).coweightEquiv.injective <| by
    rw [LinearEquiv.apply_symm_apply, Equiv.coweightEquiv_apply,
      ← hXY.coe_restrictAutHom_coweightMap, ← Equiv.coweightEquiv_apply,
      LinearEquiv.apply_symm_apply]

/-- Restriction of automorphisms preserves the root-index permutation. -/
@[simp] theorem restrictAutHom_indexEquiv (g : P.latticeAut X₀ Y₀) :
    (hXY.restrictAutHom g).indexEquiv = (g : P.Aut).indexEquiv := (rfl)

/-- Restriction sends each ambient root reflection to the reflection of `hXY.restrict`. -/
@[simp] theorem restrictAutHom_reflection (i : ι) :
    hXY.restrictAutHom ⟨Equiv.reflection P i, hXY.reflection_mem_latticeAut i⟩ =
      Equiv.reflection hXY.restrict i :=
  Equiv.weightHom_injective _ <| LinearEquiv.ext fun x ↦
    Subtype.ext (hXY.restrict_coe_reflection i x).symm

/-- Restriction maps the ambient Weyl subgroup viewed inside `P.latticeAut X₀ Y₀` onto
`hXY.restrict.weylGroup`. -/
theorem weylGroup_subgroupOf_map_restrictAutHom :
    (P.weylGroup.subgroupOf (P.latticeAut X₀ Y₀)).map hXY.restrictAutHom =
      hXY.restrict.weylGroup := by
  let S₀ : Set (P.latticeAut X₀ Y₀) :=
    range fun i ↦ ⟨Equiv.reflection P i, hXY.reflection_mem_latticeAut i⟩
  have hS₀ : (Subgroup.closure S₀).map (P.latticeAut X₀ Y₀).subtype = P.weylGroup := by
    rw [MonoidHom.map_closure, ← range_comp, weylGroup]
    rfl
  rw [← hS₀, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective (P.latticeAut X₀ Y₀).subtype_injective,
    MonoidHom.map_closure, ← range_comp, weylGroup]
  exact congrArg Subgroup.closure <| congrArg range <| funext hXY.restrictAutHom_reflection

section IsBaseChangeWeight

variable (hX : IsBaseChange S X₀.subtype)
include hX

/-- Lattice restriction of automorphisms is injective when `X₀.subtype` exhibits `M` as a base
change along `R → S`. -/
theorem restrictAutHom_injective : Injective hXY.restrictAutHom := by
  intro g₁ g₂ hg
  refine Subtype.ext <| Equiv.weightHom_injective P <| LinearEquiv.toLinearMap_injective <|
    hX.algHom_ext _ _ fun x ↦ ?_
  have hcoe (g : P.latticeAut X₀ Y₀) :
      (Equiv.weightHom P (g : P.Aut) : M →ₗ[S] M) (X₀.subtype x) =
        ((hXY.restrictAutHom g • x : X₀) : M) :=
    (hXY.coe_restrictAutHom_smul g x).symm
  rw [hcoe, hcoe, hg]

/-- Restriction reflects and preserves membership in the Weyl group when `X₀.subtype` exhibits
`M` as a base change along `R → S`. -/
@[simp] theorem restrictAutHom_mem_weylGroup_iff {g : P.latticeAut X₀ Y₀} :
    hXY.restrictAutHom g ∈ hXY.restrict.weylGroup ↔ (g : P.Aut) ∈ P.weylGroup := by
  rw [← hXY.weylGroup_subgroupOf_map_restrictAutHom,
    Subgroup.mem_map_iff_mem (hXY.restrictAutHom_injective hX), Subgroup.mem_subgroupOf]

/-- **Lattice restriction identifies `hXY.restrict.weylGroup` with `P.weylGroup`** when
`X₀.subtype` satisfies `IsBaseChange S`. -/
noncomputable def weylGroupMulEquiv : hXY.restrict.weylGroup ≃* P.weylGroup :=
  ((Subgroup.subgroupOfEquivOfLe hXY.weylGroup_le_latticeAut).symm.trans
    ((Subgroup.equivMapOfInjective _ hXY.restrictAutHom (hXY.restrictAutHom_injective hX)).trans
      (MulEquiv.subgroupCongr hXY.weylGroup_subgroupOf_map_restrictAutHom))).symm

/-- Coercing `(hXY.weylGroupMulEquiv hX).symm w` to `hXY.restrict.Aut` applies
`hXY.restrictAutHom`. -/
@[simp] theorem coe_weylGroupMulEquiv_symm_apply (w : P.weylGroup) :
    ((hXY.weylGroupMulEquiv hX).symm w : hXY.restrict.Aut) =
      hXY.restrictAutHom ⟨w.val, hXY.weylGroup_le_latticeAut w.property⟩ := by
  simp [weylGroupMulEquiv, Subgroup.subgroupOfEquivOfLe]

/-- `hXY.weylGroupMulEquiv hX` extends the weight action of `w` on `X₀`. -/
@[simp] theorem weylGroupMulEquiv_smul_coe (w : hXY.restrict.weylGroup) (x : X₀) :
    ((hXY.weylGroupMulEquiv hX w : P.Aut) • (x : M)) = ((w • x : X₀) : M) := by
  have hw := congrArg (fun u : hXY.restrict.weylGroup ↦ ((u • x : X₀) : M))
    ((hXY.weylGroupMulEquiv hX).symm_apply_apply w)
  nth_rw 1 [Subgroup.smul_def] at hw
  rw [coe_weylGroupMulEquiv_symm_apply, coe_restrictAutHom_smul] at hw
  exact hw

/-- `hXY.weylGroupMulEquiv hX` extends the contravariant coweight map of `w` on `Y₀`. -/
@[simp] theorem weylGroupMulEquiv_coweightMap_coe (w : hXY.restrict.weylGroup) (y : Y₀) :
    (hXY.weylGroupMulEquiv hX w : P.Aut).coweightMap (y : N) =
      ((w : hXY.restrict.Aut).coweightMap y : N) := by
  have hw := congrArg (fun u : hXY.restrict.weylGroup ↦ ((u : hXY.restrict.Aut).coweightMap y : N))
    ((hXY.weylGroupMulEquiv hX).symm_apply_apply w).symm
  simpa only [coe_weylGroupMulEquiv_symm_apply, coe_restrictAutHom_coweightMap] using hw.symm

/-- `hXY.weylGroupMulEquiv hX` extends the forward coweight action of `w` on `Y₀`. -/
@[simp] theorem weylGroupMulEquiv_coweightEquiv_symm_coe (w : hXY.restrict.weylGroup) (y : Y₀) :
    ((hXY.weylGroupMulEquiv hX w : P.Aut).coweightEquiv.symm (y : N)) =
      ((w : hXY.restrict.Aut).coweightEquiv.symm y : N) := by
  have hw := congrArg
    (fun u : hXY.restrict.weylGroup ↦ ((u : hXY.restrict.Aut).coweightEquiv.symm y : N))
    ((hXY.weylGroupMulEquiv hX).symm_apply_apply w).symm
  simpa only [coe_weylGroupMulEquiv_symm_apply, coe_restrictAutHom_coweightEquiv_symm] using hw.symm

/-- `hXY.weylGroupMulEquiv hX` preserves the root-index permutation. -/
@[simp] theorem weylGroupMulEquiv_indexEquiv (w : hXY.restrict.weylGroup) :
    (hXY.weylGroupMulEquiv hX w : P.Aut).indexEquiv = (w : hXY.restrict.Aut).indexEquiv := by
  have hw := congrArg (fun u : hXY.restrict.weylGroup ↦ (u : hXY.restrict.Aut).indexEquiv)
    ((hXY.weylGroupMulEquiv hX).symm_apply_apply w).symm
  simpa only [coe_weylGroupMulEquiv_symm_apply, restrictAutHom_indexEquiv] using hw.symm

/-- `(hXY.weylGroupMulEquiv hX).symm` sends each indexed reflection of `P` to that of
`hXY.restrict`. -/
@[simp] theorem weylGroupMulEquiv_symm_ofIdx (i : ι) :
    (hXY.weylGroupMulEquiv hX).symm (weylGroup.ofIdx P i) = weylGroup.ofIdx hXY.restrict i :=
  Subtype.ext (by rw [coe_weylGroupMulEquiv_symm_apply]; exact hXY.restrictAutHom_reflection i)

/-- `hXY.weylGroupMulEquiv hX` preserves indexed reflections. -/
@[simp] theorem weylGroupMulEquiv_ofIdx (i : ι) :
    hXY.weylGroupMulEquiv hX (weylGroup.ofIdx hXY.restrict i) = weylGroup.ofIdx P i :=
  ((hXY.weylGroupMulEquiv hX).eq_symm_apply).mp (hXY.weylGroupMulEquiv_symm_ofIdx hX i).symm

end IsBaseChangeWeight

section IsBaseChange

variable [Free R Y₀] [Module.Finite R Y₀]
  (hX : IsBaseChange S X₀.subtype) (hY : IsBaseChange S Y₀.subtype)

/-- **Scalar extension of `hXY.restrict` is canonically equivalent to `P`** when the inclusions of
`X₀` and `Y₀` exhibit `M` and `N` as base changes along `R → S`. -/
noncomputable def baseChangeEquiv : (hXY.restrict.baseChange S).Equiv P where
  weightMap := hX.equiv.toLinearMap
  coweightMap := hY.equiv.symm.toLinearMap
  indexEquiv := _root_.Equiv.refl ι
  weight_coweight_transpose := LinearMap.ext fun n ↦ by
    have hcomp :
        (hX.equiv.toLinearMap.dualMap ∘ₗ P.flip.toPerfPair.toLinearMap) ∘ₗ hY.equiv.toLinearMap =
          ((hXY.restrict.baseChange S).flip.toPerfPair.toLinearMap ∘ₗ
            hY.equiv.symm.toLinearMap) ∘ₗ hY.equiv.toLinearMap := by
      refine AlgebraTensorModule.ext fun b y ↦ AlgebraTensorModule.ext fun a x ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      simp [hX.equiv_tmul, hY.equiv_tmul]; ring
    simpa using congr($hcomp (hY.equiv.symm n))
  root_weightMap := by ext i; simp [hX.equiv_tmul]
  coroot_coweightMap := by ext i; simpa using hY.equiv_symm_apply (hXY.restrict.coroot i)
  bijective_weightMap := hX.equiv.bijective
  bijective_coweightMap := hY.equiv.symm.bijective

/-- The weight equivalence of `hXY.baseChangeEquiv hX hY` is `hX.equiv`. -/
@[simp] theorem baseChangeEquiv_weightEquiv : (hXY.baseChangeEquiv hX hY).weightEquiv = hX.equiv :=
  LinearEquiv.toLinearMap_injective rfl

/-- The forward coweight equivalence of `hXY.baseChangeEquiv hX hY` is `hY.equiv`. -/
@[simp] theorem baseChangeEquiv_coweightEquiv_symm :
    (hXY.baseChangeEquiv hX hY).coweightEquiv.symm = hY.equiv :=
  LinearEquiv.symm_symm hY.equiv ▸ congrArg LinearEquiv.symm (LinearEquiv.toLinearMap_injective rfl)

/-- Evaluating the contravariant coweight map of `hXY.baseChangeEquiv hX hY` on an included
coweight lattice element `(y : N)` gives `1 ⊗ₜ[R] y`. -/
@[simp] theorem baseChangeEquiv_coweightMap_coe (y : Y₀) :
    (hXY.baseChangeEquiv hX hY).coweightMap (y : N) = 1 ⊗ₜ[R] y :=
  hY.equiv_symm_apply y

/-- `hXY.baseChangeEquiv hX hY` acts as the identity on root indices. -/
@[simp] theorem baseChangeEquiv_indexEquiv :
    (hXY.baseChangeEquiv hX hY).indexEquiv = _root_.Equiv.refl ι := (rfl)

private theorem autCongr_autBaseChangeHom_weightEquiv_coe (u : hXY.restrict.Aut) (x : X₀) :
    ((hXY.baseChangeEquiv hX hY).autCongr (hXY.restrict.autBaseChangeHom S u)).weightEquiv x =
      u.weightEquiv x := by
  have h := (hXY.baseChangeEquiv hX hY).autCongr_smul
    (hXY.restrict.autBaseChangeHom S u) (1 ⊗ₜ[R] x)
  rwa [hXY.restrict.autBaseChangeHom_smul_tmul, baseChangeEquiv_weightEquiv,
    hX.equiv_tmul, hX.equiv_tmul, one_smul, one_smul] at h

private theorem autCongr_autBaseChangeHom_coweightEquiv_symm_coe (u : hXY.restrict.Aut) (y : Y₀) :
    ((hXY.baseChangeEquiv hX hY).autCongr
      (hXY.restrict.autBaseChangeHom S u)).coweightEquiv.symm y = u.coweightEquiv.symm y := by
  let e := hXY.baseChangeEquiv hX hY
  let g := hXY.restrict.autBaseChangeHom S u
  have h : (e.autCongr g).coweightEquiv.symm (e.coweightEquiv.symm (1 ⊗ₜ[R] y)) =
      e.coweightEquiv.symm (g.coweightEquiv.symm (1 ⊗ₜ[R] y)) :=
    (e.autCongr g).coweightEquiv.injective <| by
      rw [LinearEquiv.apply_symm_apply, e.coweightEquiv_autCongr_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rwa [hXY.restrict.autBaseChangeHom_coweightEquiv_symm_tmul,
    baseChangeEquiv_coweightEquiv_symm, hY.equiv_tmul, hY.equiv_tmul, one_smul, one_smul] at h

include hX hY in
/-- Extending an automorphism of `hXY.restrict` to `P` along `hX` and `hY` lands in
`P.latticeAut X₀ Y₀`. -/
theorem autCongr_autBaseChangeHom_mem_latticeAut (u : hXY.restrict.Aut) :
    (hXY.baseChangeEquiv hX hY).autCongr (hXY.restrict.autBaseChangeHom S u) ∈
      P.latticeAut X₀ Y₀ :=
  mem_latticeAut_of_comp Subtype.range_coe.symm Subtype.range_coe.symm u.weightEquiv.surjective
    u.coweightEquiv.symm.surjective (hXY.autCongr_autBaseChangeHom_weightEquiv_coe hX hY u)
    (hXY.autCongr_autBaseChangeHom_coweightEquiv_symm_coe hX hY u)

include hX hY in
/-- **Scalar extension of integral automorphisms** into `P.latticeAut X₀ Y₀`. -/
noncomputable def extendAutHom : hXY.restrict.Aut →* P.latticeAut X₀ Y₀ :=
  ((hXY.baseChangeEquiv hX hY).autCongr.toMonoidHom.comp
    (hXY.restrict.autBaseChangeHom S)).codRestrict _
    (hXY.autCongr_autBaseChangeHom_mem_latticeAut hX hY)

/-- Coercing `hXY.extendAutHom hX hY u` to `P.Aut` applies `autCongr` to `autBaseChangeHom`. -/
theorem coe_extendAutHom_apply (u : hXY.restrict.Aut) : (hXY.extendAutHom hX hY u : P.Aut) =
    (hXY.baseChangeEquiv hX hY).autCongr (hXY.restrict.autBaseChangeHom S u) := (rfl)

/-- Extending an automorphism of `hXY.restrict` acts on `(x : M)` by coercing `u • x`. -/
@[simp] theorem extendAutHom_smul_coe (u : hXY.restrict.Aut) (x : X₀) :
    (hXY.extendAutHom hX hY u : P.Aut) • (x : M) = ((u • x : X₀) : M) :=
  hXY.autCongr_autBaseChangeHom_weightEquiv_coe hX hY u x

/-- Extending an automorphism of `hXY.restrict` agrees with its forward coweight map on `Y₀`. -/
@[simp] theorem extendAutHom_coweightEquiv_symm_coe (u : hXY.restrict.Aut) (y : Y₀) :
    ((hXY.extendAutHom hX hY u : P.Aut).coweightEquiv.symm (y : N)) =
      (u.coweightEquiv.symm y : N) := hXY.autCongr_autBaseChangeHom_coweightEquiv_symm_coe hX hY u y

/-- Extending an automorphism preserves its root-index permutation. -/
@[simp] theorem extendAutHom_indexEquiv (u : hXY.restrict.Aut) :
    (hXY.extendAutHom hX hY u : P.Aut).indexEquiv = u.indexEquiv := by ext i; simp [extendAutHom]

/-- Restricting the scalar extension of an integral automorphism recovers that automorphism. -/
@[simp] theorem restrictAutHom_extendAutHom (u : hXY.restrict.Aut) :
    hXY.restrictAutHom (hXY.extendAutHom hX hY u) = u :=
  Equiv.weightHom_injective _ <| LinearEquiv.ext fun x ↦
    Subtype.ext (hXY.extendAutHom_smul_coe hX hY u x)

/-- Extending an automorphism of `hXY.restrict` agrees with its contravariant coweight map on
`Y₀`. -/
@[simp] theorem extendAutHom_coweightMap_coe (u : hXY.restrict.Aut) (y : Y₀) :
    (hXY.extendAutHom hX hY u : P.Aut).coweightMap (y : N) = (u.coweightMap y : N) := by
  rw [← hXY.coe_restrictAutHom_coweightMap (hXY.extendAutHom hX hY u) y,
    hXY.restrictAutHom_extendAutHom]

/-- Extending the restriction of a lattice-preserving automorphism recovers that automorphism. -/
@[simp] theorem extendAutHom_restrictAutHom (g : P.latticeAut X₀ Y₀) :
    hXY.extendAutHom hX hY (hXY.restrictAutHom g) = g := by
  refine Subtype.ext <| Equiv.weightHom_injective P <| LinearEquiv.toLinearMap_injective <|
    hX.algHom_ext _ _ fun x ↦ ?_
  -- `Equiv.weightHom P a m` is `a • m` by definition of `DistribMulAction P.Aut M`.
  have hsmul (a : P.Aut) : (Equiv.weightHom P a : M →ₗ[S] M) (X₀.subtype x) = a • (x : M) := rfl
  simp only [hsmul, extendAutHom_smul_coe, coe_restrictAutHom_smul]

include hX hY in
/-- **Scalar extension and lattice restriction give an isomorphism
`hXY.restrict.Aut ≃* P.latticeAut X₀ Y₀`** when `Y₀` is finite free over `R` and the inclusions
of `X₀` and `Y₀` exhibit `M` and `N` as base changes along `R → S`. -/
noncomputable def autMulEquiv : hXY.restrict.Aut ≃* P.latticeAut X₀ Y₀ where
  toFun := hXY.extendAutHom hX hY
  invFun := hXY.restrictAutHom
  left_inv := hXY.restrictAutHom_extendAutHom hX hY
  right_inv := hXY.extendAutHom_restrictAutHom hX hY
  map_mul' := map_mul (hXY.extendAutHom hX hY)

/-- Applying `hXY.autMulEquiv hX hY` is `hXY.extendAutHom hX hY`. -/
@[simp] theorem autMulEquiv_apply (u : hXY.restrict.Aut) :
    hXY.autMulEquiv hX hY u = hXY.extendAutHom hX hY u := (rfl)

/-- Applying `(hXY.autMulEquiv hX hY).symm` is `hXY.restrictAutHom`. -/
@[simp] theorem autMulEquiv_symm_apply (g : P.latticeAut X₀ Y₀) :
    (hXY.autMulEquiv hX hY).symm g = hXY.restrictAutHom g := (rfl)

/-- Scalar extension sends each restricted reflection to the ambient reflection. -/
@[simp] theorem extendAutHom_reflection (i : ι) :
    (hXY.extendAutHom hX hY (Equiv.reflection hXY.restrict i) : P.Aut) =
      Equiv.reflection P i := by
  rw [← hXY.restrictAutHom_reflection i, hXY.extendAutHom_restrictAutHom]

/-- Extension preserves and reflects membership in the Weyl group. -/
@[simp] theorem extendAutHom_mem_weylGroup_iff {u : hXY.restrict.Aut} :
    (hXY.extendAutHom hX hY u : P.Aut) ∈ P.weylGroup ↔ u ∈ hXY.restrict.weylGroup := by
  rw [← hXY.restrictAutHom_mem_weylGroup_iff hX, hXY.restrictAutHom_extendAutHom]

/-- Extension maps `hXY.restrict.weylGroup` onto `P.weylGroup` viewed inside
`P.latticeAut X₀ Y₀`. -/
theorem weylGroup_map_extendAutHom :
    hXY.restrict.weylGroup.map (hXY.extendAutHom hX hY) =
      P.weylGroup.subgroupOf (P.latticeAut X₀ Y₀) :=
  (Subgroup.map_symm_eq_iff_map_eq (K := _) (e := hXY.autMulEquiv hX hY)).mp
    hXY.weylGroup_subgroupOf_map_restrictAutHom

/-- Coercing `hXY.weylGroupMulEquiv hX w` to `P.Aut` applies `hXY.extendAutHom hX hY`.

Not a `simp` lemma: the right-hand side requires `hY`, `[Free R Y₀]`, and `[Module.Finite R Y₀]`;
use `weylGroupMulEquiv_smul_coe`, `weylGroupMulEquiv_coweightMap_coe`,
`weylGroupMulEquiv_coweightEquiv_symm_coe`, and `weylGroupMulEquiv_indexEquiv` for
hypothesis-free `simp` evaluation. -/
theorem coe_weylGroupMulEquiv_apply (w : hXY.restrict.weylGroup) :
    (hXY.weylGroupMulEquiv hX w : P.Aut) = hXY.extendAutHom hX hY w := by
  have hw := congrArg (fun x : hXY.restrict.weylGroup ↦ (x : hXY.restrict.Aut))
    ((hXY.weylGroupMulEquiv hX).symm_apply_apply w).symm
  rw [hXY.coe_weylGroupMulEquiv_symm_apply hX] at hw
  exact congrArg (fun g : P.latticeAut X₀ Y₀ ↦ (g : P.Aut))
    ((congrArg (hXY.extendAutHom hX hY) hw).trans (hXY.extendAutHom_restrictAutHom hX hY _)).symm

end IsBaseChange

end IsDualLatticePair

end DualLatticePair

section FractionField

variable {ι R K M N : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower R K M]
  [AddCommGroup N] [Module K N] [Module R N] [IsScalarTower R K N]
  {P : RootPairing ι K M N} {X₀ : Submodule R M} {Y₀ : Submodule R N}
  [X₀.IsFullLattice K] [Module.Free R Y₀] [Y₀.IsFullLattice K]

/-- **For full lattices over an integral domain in its fraction field with free coweight lattice,
the integral automorphisms are isomorphic to the lattice-preserving automorphisms of the ambient
pairing.** -/
noncomputable def IsDualLatticePair.autMulEquivOfIsFullLattice (hXY : P.IsDualLatticePair X₀ Y₀) :
    hXY.restrict.Aut ≃* P.latticeAut X₀ Y₀ := by
  have : Module.Finite R Y₀ := Submodule.IsLattice.finite K Y₀
  have : Module.Free R X₀ := .of_isPerfPair hXY.restrict.toLinearMap
  exact hXY.autMulEquiv (Submodule.isBaseChange_subtype X₀) (Submodule.isBaseChange_subtype Y₀)

/-- On `(X₀, Y₀)`, `autMulEquivOfIsFullLattice.symm` is lattice restriction `restrictAutHom`. -/
@[simp] theorem IsDualLatticePair.autMulEquivOfIsFullLattice_symm_apply
    (hXY : P.IsDualLatticePair X₀ Y₀) (g : P.latticeAut X₀ Y₀) :
    hXY.autMulEquivOfIsFullLattice.symm g = hXY.restrictAutHom g := by
  simp [autMulEquivOfIsFullLattice]

/-- `autMulEquivOfIsFullLattice` extends the weight action of `u` on `X₀`. -/
@[simp] theorem IsDualLatticePair.autMulEquivOfIsFullLattice_smul_coe
    (hXY : P.IsDualLatticePair X₀ Y₀) (u : hXY.restrict.Aut) (x : X₀) :
    (hXY.autMulEquivOfIsFullLattice u : P.Aut) • (x : M) = ((u • x : X₀) : M) := by
  rw [← hXY.coe_restrictAutHom_smul, ← autMulEquivOfIsFullLattice_symm_apply,
    MulEquiv.symm_apply_apply]

/-- `autMulEquivOfIsFullLattice` extends the contravariant coweight map of `u` on `Y₀`. -/
@[simp] theorem IsDualLatticePair.autMulEquivOfIsFullLattice_coweightMap_coe
    (hXY : P.IsDualLatticePair X₀ Y₀) (u : hXY.restrict.Aut) (y : Y₀) :
    (hXY.autMulEquivOfIsFullLattice u : P.Aut).coweightMap (y : N) = (u.coweightMap y : N) := by
  rw [← hXY.coe_restrictAutHom_coweightMap, ← hXY.autMulEquivOfIsFullLattice_symm_apply,
    MulEquiv.symm_apply_apply]

/-- `autMulEquivOfIsFullLattice` extends the forward coweight action of `u` on `Y₀`. -/
@[simp] theorem IsDualLatticePair.autMulEquivOfIsFullLattice_coweightEquiv_symm_coe
    (hXY : P.IsDualLatticePair X₀ Y₀) (u : hXY.restrict.Aut) (y : Y₀) :
    ((hXY.autMulEquivOfIsFullLattice u : P.Aut).coweightEquiv.symm (y : N)) =
      (u.coweightEquiv.symm y : N) := by
  rw [← hXY.coe_restrictAutHom_coweightEquiv_symm, ← hXY.autMulEquivOfIsFullLattice_symm_apply,
    MulEquiv.symm_apply_apply]

/-- `autMulEquivOfIsFullLattice` preserves the root-index permutation. -/
@[simp] theorem IsDualLatticePair.autMulEquivOfIsFullLattice_indexEquiv
    (hXY : P.IsDualLatticePair X₀ Y₀) (u : hXY.restrict.Aut) :
    (hXY.autMulEquivOfIsFullLattice u : P.Aut).indexEquiv = u.indexEquiv := by
  rw [← hXY.restrictAutHom_indexEquiv, ← autMulEquivOfIsFullLattice_symm_apply,
    MulEquiv.symm_apply_apply]

/-- When `Module.Free R X₀` and `Module.Finite R Y₀` are available as instances,
`autMulEquivOfIsFullLattice` agrees with `extendAutHom` along the lattice base-change maps.

Not a `simp` lemma: the right-hand side requires `[Module.Free R X₀]` and `[Module.Finite R Y₀]`;
use `autMulEquivOfIsFullLattice_smul_coe`, `autMulEquivOfIsFullLattice_coweightMap_coe`,
`autMulEquivOfIsFullLattice_coweightEquiv_symm_coe`, and `autMulEquivOfIsFullLattice_indexEquiv`
for hypothesis-free `simp` evaluation. -/
theorem IsDualLatticePair.autMulEquivOfIsFullLattice_apply (hXY : P.IsDualLatticePair X₀ Y₀)
    [Module.Free R X₀] [Module.Finite R Y₀] (u : hXY.restrict.Aut) :
    hXY.autMulEquivOfIsFullLattice u = hXY.extendAutHom (Submodule.isBaseChange_subtype X₀)
      (Submodule.isBaseChange_subtype Y₀) u := by
  apply hXY.autMulEquivOfIsFullLattice.symm.injective; simp [autMulEquivOfIsFullLattice]

end FractionField

section UnitTmul

variable {ι R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  (D : RootPairing ι R X Y) [Free R Y] [Module.Finite R Y]

variable (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]

private theorem range_mk_one_pairing_mem_range :
    ∀ x ∈ LinearMap.range (TensorProduct.mk R S X 1),
      ∀ y ∈ LinearMap.range (TensorProduct.mk R S Y 1),
      (D.baseChange S).toLinearMap x y ∈ (algebraMap R S).range := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨D.toLinearMap x y, by simp⟩

private theorem unitTmul_restrictScalarsRange₂_apply [Free R X] (x : X) (y : Y) :
    LinearMap.restrictScalarsRange₂ (LinearMap.range (TensorProduct.mk R S X 1)).subtype
      (LinearMap.range (TensorProduct.mk R S Y 1)).subtype (Algebra.linearMap R S)
      (FaithfulSMul.algebraMap_injective R S) (D.baseChange S).toLinearMap
      (fun x y ↦ range_mk_one_pairing_mem_range D S x x.property y y.property)
      (TensorProduct.unitTmulEquiv R S X x) (TensorProduct.unitTmulEquiv R S Y y) =
    D.toLinearMap x y := by
  apply FaithfulSMul.algebraMap_injective R S
  rw [← Algebra.linearMap_apply]
  exact (LinearMap.restrictScalarsRange₂_apply _ _ _ _ _ _ _ _).trans (by simp)

/-- **The unit-tensor submodules `1 ⊗ X` and `1 ⊗ Y` form a dual `R`-lattice pair inside
`D.baseChange S`** for every root pairing `D` with finite free coweight module. -/
theorem isDualLatticePair_range_mk_one :
    (D.baseChange S).IsDualLatticePair (LinearMap.range (TensorProduct.mk R S X 1))
      (LinearMap.range (TensorProduct.mk R S Y 1)) := by
  refine
    { range_root_subset := by rintro _ ⟨i, rfl⟩; exact ⟨D.root i, by simp⟩
      range_coroot_subset := by rintro _ ⟨i, rfl⟩; exact ⟨D.coroot i, by simp⟩
      pairing_mem_range := range_mk_one_pairing_mem_range D S
      isPerfPair := ?_ }
  have : Free R X := .of_isPerfPair D.toLinearMap
  refine LinearMap.IsPerfPair.congr (p := D.toLinearMap)
    (TensorProduct.unitTmulEquiv R S X).symm (TensorProduct.unitTmulEquiv R S Y).symm _ ?_
  ext x y
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm]
  exact unitTmul_restrictScalarsRange₂_apply D S x y

/-- **A root pairing `D` with finite free coweight module is canonically equivalent to the
restriction of `D.baseChange S` to the unit-tensor lattices `1 ⊗ X` and `1 ⊗ Y`.** -/
noncomputable def unitTmulRootPairingEquiv :
    D.Equiv (D.isDualLatticePair_range_mk_one S).restrict := by
  have : Free R X := .of_isPerfPair D.toLinearMap
  refine
    { weightMap := (TensorProduct.unitTmulEquiv R S X).toLinearMap
      coweightMap := (TensorProduct.unitTmulEquiv R S Y).symm.toLinearMap
      indexEquiv := _root_.Equiv.refl ι
      weight_coweight_transpose := ?_
      root_weightMap := by ext i; simp
      coroot_coweightMap := by
        ext i; exact (TensorProduct.unitTmulEquiv R S Y).injective (Subtype.ext (by simp))
      bijective_weightMap := (TensorProduct.unitTmulEquiv R S X).bijective
      bijective_coweightMap := (TensorProduct.unitTmulEquiv R S Y).symm.bijective }
  ext y x
  obtain ⟨y₀, rfl⟩ := (TensorProduct.unitTmulEquiv R S Y).surjective y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.dualMap_apply,
    LinearEquiv.symm_apply_apply]
  exact unitTmul_restrictScalarsRange₂_apply D S x y₀

/-- Coercing `(D.unitTmulRootPairingEquiv S).weightMap x` to `S ⊗[R] X` gives `1 ⊗ₜ[R] x`. -/
@[simp] theorem coe_unitTmulRootPairingEquiv_weightMap (x : X) :
    ((D.unitTmulRootPairingEquiv S).weightMap x : S ⊗[R] X) = 1 ⊗ₜ[R] x := by
  have : Free R X := .of_isPerfPair D.toLinearMap
  exact TensorProduct.coe_unitTmulEquiv_apply x

/-- The weight equivalence of `D.unitTmulRootPairingEquiv S` is `TensorProduct.unitTmulEquiv`. -/
@[simp] theorem unitTmulRootPairingEquiv_weightEquiv [Module.Flat R X] :
    (D.unitTmulRootPairingEquiv S).weightEquiv = TensorProduct.unitTmulEquiv R S X :=
  LinearEquiv.ext fun x ↦ Subtype.ext <| by simp [coe_unitTmulRootPairingEquiv_weightMap]

/-- The forward coweight equivalence of `D.unitTmulRootPairingEquiv S` is
`TensorProduct.unitTmulEquiv`. -/
@[simp] theorem unitTmulRootPairingEquiv_coweightEquiv_symm :
    (D.unitTmulRootPairingEquiv S).coweightEquiv.symm = TensorProduct.unitTmulEquiv R S Y :=
  LinearEquiv.symm_symm (TensorProduct.unitTmulEquiv R S Y) ▸
    congrArg LinearEquiv.symm (LinearEquiv.toLinearMap_injective rfl)

/-- The contravariant coweight map of `D.unitTmulRootPairingEquiv S` recovers `y` from
`TensorProduct.unitTmulEquiv R S Y y`. -/
@[simp] theorem unitTmulRootPairingEquiv_coweightMap_unitTmulEquiv (y : Y) :
    (D.unitTmulRootPairingEquiv S).coweightMap (TensorProduct.unitTmulEquiv R S Y y) = y :=
  (TensorProduct.unitTmulEquiv R S Y).symm_apply_apply y

/-- `D.unitTmulRootPairingEquiv S` acts as the identity on root indices. -/
@[simp] theorem unitTmulRootPairingEquiv_indexEquiv :
    (D.unitTmulRootPairingEquiv S).indexEquiv = _root_.Equiv.refl ι := (rfl)

/-- **Scalar extension identifies `D.Aut` with the unit-tensor lattice stabilizer in
`(D.baseChange S).Aut`.** -/
noncomputable def autMulEquivLatticeAutBaseChange :
    D.Aut ≃* (D.baseChange S).latticeAut (LinearMap.range (TensorProduct.mk R S X 1))
      (LinearMap.range (TensorProduct.mk R S Y 1)) :=
  have : Free R X := .of_isPerfPair D.toLinearMap
  have : Module.Finite R (LinearMap.range (TensorProduct.mk R S Y 1)) :=
    .equiv (TensorProduct.unitTmulEquiv R S Y)
  (D.unitTmulRootPairingEquiv S).autCongr.trans
    ((D.isDualLatticePair_range_mk_one S).autMulEquiv
      TensorProduct.isBaseChange_subtype_range_mk_one
      TensorProduct.isBaseChange_subtype_range_mk_one)

/-- Coercing `D.autMulEquivLatticeAutBaseChange S g` to `(D.baseChange S).Aut` is
`D.autBaseChangeHom S g`. -/
@[simp] theorem coe_autMulEquivLatticeAutBaseChange_apply (g : D.Aut) :
    (D.autMulEquivLatticeAutBaseChange S g : (D.baseChange S).Aut) = D.autBaseChangeHom S g := by
  have : Free R X := .of_isPerfPair D.toLinearMap
  refine Equiv.weightHom_injective (D.baseChange S) <| LinearEquiv.toLinearMap_injective <|
    (TensorProduct.isBaseChange R X S).algHom_ext _ _ fun x ↦ ?_
  -- `Equiv.weightHom (D.baseChange S) a m` is `a • m` by definition of `DistribMulAction`.
  have hsmul (a : (D.baseChange S).Aut) (m : S ⊗[R] X) :
      (Equiv.weightHom (D.baseChange S) a : (S ⊗[R] X) →ₗ[S] (S ⊗[R] X)) m = a • m := rfl
  have hcoe (m : X) :
      ((D.unitTmulRootPairingEquiv S).weightEquiv m : S ⊗[R] X) = (1 : S) ⊗ₜ[R] m := by
    rw [Equiv.weightEquiv_apply, coe_unitTmulRootPairingEquiv_weightMap]
  simp only [TensorProduct.mk_apply, hsmul, D.autBaseChangeHom_smul_tmul S]
  rw [← hcoe x, autMulEquivLatticeAutBaseChange, MulEquiv.trans_apply,
    IsDualLatticePair.autMulEquiv_apply, IsDualLatticePair.extendAutHom_smul_coe,
    (D.unitTmulRootPairingEquiv S).autCongr_smul, hcoe (g • x)]

/-- Restriction to the unit-tensor lattices and pullback along `unitTmulRootPairingEquiv` is the
inverse of `autMulEquivLatticeAutBaseChange`. -/
@[simp] theorem autMulEquivLatticeAutBaseChange_symm_apply
    (g : (D.baseChange S).latticeAut (LinearMap.range (TensorProduct.mk R S X 1))
      (LinearMap.range (TensorProduct.mk R S Y 1))) :
    (D.autMulEquivLatticeAutBaseChange S).symm g = (D.unitTmulRootPairingEquiv S).autCongr.symm
      ((D.isDualLatticePair_range_mk_one S).restrictAutHom g) := (rfl)

/-- Every extended automorphism `D.autBaseChangeHom S g` preserves `1 ⊗ X` and `1 ⊗ Y`. -/
theorem autBaseChangeHom_mem_latticeAut (g : D.Aut) :
    D.autBaseChangeHom S g ∈ (D.baseChange S).latticeAut
      (LinearMap.range (TensorProduct.mk R S X 1))
      (LinearMap.range (TensorProduct.mk R S Y 1)) :=
  D.coe_autMulEquivLatticeAutBaseChange_apply S g ▸ SetLike.coe_mem _

/-- Extending the pullback of a restricted unit-tensor automorphism recovers the ambient
automorphism. -/
@[simp] theorem autBaseChangeHom_autCongr_symm_restrictAutHom
    (g : (D.baseChange S).latticeAut (LinearMap.range (TensorProduct.mk R S X 1))
      (LinearMap.range (TensorProduct.mk R S Y 1))) :
    D.autBaseChangeHom S ((D.unitTmulRootPairingEquiv S).autCongr.symm
      ((D.isDualLatticePair_range_mk_one S).restrictAutHom g)) = g := by
  rw [← D.coe_autMulEquivLatticeAutBaseChange_apply S,
    ← D.autMulEquivLatticeAutBaseChange_symm_apply S, MulEquiv.apply_symm_apply]

/-- **The exact range of `D.autBaseChangeHom S` is the subgroup of automorphisms of
`D.baseChange S` preserving the unit-tensor lattices `1 ⊗ X` and `1 ⊗ Y`.** -/
theorem range_autBaseChangeHom :
    (D.autBaseChangeHom S).range = (D.baseChange S).latticeAut
      (LinearMap.range (TensorProduct.mk R S X 1))
      (LinearMap.range (TensorProduct.mk R S Y 1)) := by
  have hcomp : D.autBaseChangeHom S =
      ((D.baseChange S).latticeAut (LinearMap.range (TensorProduct.mk R S X 1))
        (LinearMap.range (TensorProduct.mk R S Y 1))).subtype.comp
          ↑(D.autMulEquivLatticeAutBaseChange S) :=
    MonoidHom.ext fun g ↦ (D.coe_autMulEquivLatticeAutBaseChange_apply S g).symm
  rw [hcomp, MonoidHom.range_comp, MulEquiv.range_eq_top, Subgroup.map_top, Subgroup.range_subtype]

end UnitTmul

end RootPairing
