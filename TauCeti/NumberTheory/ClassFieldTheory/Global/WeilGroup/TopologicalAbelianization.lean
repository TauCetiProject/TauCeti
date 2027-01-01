/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Quasicharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.GaloisCharacter.FiniteOrder
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

/-!
# The topological abelianization of the global Weil group

Let `K` be a number field with global Weil group `W_K`. This file constructs the continuous
homomorphism `W_K → C_K` to the idele class group, and proves that it identifies the topological
abelianization `W_K ⧸ closure [W_K, W_K]` with `C_K`. So the quasicharacters of `W_K`, that is, its
continuous homomorphisms to `ℂˣ`, are the Hecke characters of `K`.

The homomorphism is the composite `W_K → W_{L/K} → C_K` for every finite Galois extension `L/K` with
an embedding `L → Kˢ`. The maps to `W_{L/K}` are determined only up to conjugation, but the
composite does not depend on a choice, because `C_K` is commutative. An element of its kernel has
the same image in each `W_{L/K}` as an element of the commutator subgroup of `W_K`. The kernels of
the maps `W_K → W_{L/K}` are arbitrarily small, so the element lies in the closure of the commutator
subgroup.

The homomorphism is normalized by the arithmetic Artin map: the Artin symbol in `Gal(Kˢ/K)^ab` of
the image of `w ∈ W_K` in `C_K` is the class of the image of `w` in `Gal(Kˢ/K)`. For the geometric
normalization of reciprocity it is replaced by its inverse. In the arithmetic normalization the
Hecke character `|·| ^ s` corresponds to the quasicharacter `‖·‖ ^ (-s)` of `W_K`. The Hecke
characters of finite order correspond to the quasicharacters that come from `Gal(Kˢ/K)`.

## Main definitions

All in the namespace `TauCeti.ClassFieldTheory`:

* `globalWeilToIdeleClass K`: the continuous homomorphism `W_K → C_K`.
* `globalWeilTopologicalAbelianizationEquiv K`: the isomorphism of topological groups from the
  topological abelianization of `W_K` to `C_K`.
* `globalWeilHomEquiv K A`: the multiplicative equivalence between the continuous homomorphisms
  `C_K → A` and `W_K → A`, for a commutative `T1` topological monoid `A`.

## Main results

* `AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative`: the homomorphism `W_K → C_K` factors
  through each `W_{L/K}`.
* `TauCeti.ClassFieldTheory.isOpenQuotientMap_globalWeilToIdeleClass`,
  `TauCeti.ClassFieldTheory.ker_globalWeilToIdeleClass`: it is an open quotient map whose kernel is
  the closure of the commutator subgroup.
* `TauCeti.ClassFieldTheory.absoluteGlobalArtinMap_globalWeilToIdeleClass`,
  `AlgHom.globalArtinMap_globalWeilToIdeleClass`: compatibility with the Artin maps.
* `AlgHom.globalWeilHomEquiv_normPow_apply`,
  `TauCeti.ClassFieldTheory.globalWeilHomEquiv_normPow`: the quasicharacter of the Hecke character
  `|·| ^ s`.
* `ContinuousMonoidHom.ideleClassCharacter_globalWeilToIdeleClass`,
  `TauCeti.ClassFieldTheory.exists_comp_globalWeilToAbsolute_eq_globalWeilHomEquiv_iff`: the
  quasicharacters that come from the absolute Galois group.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters XIV and XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields Topology

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-! ### The homomorphism to the idele class group -/

/-- **The homomorphism `W_K → C_K`** from the global Weil group to the idele class group. It is
defined through `W_{K/K}`, and it is the composite `W_K → W_{L/K} → C_K` for every finite Galois
extension `L/K` (`AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative`). -/
def globalWeilToIdeleClass : GlobalWeilGroup K →ₜ* IdeleClassGroup (𝓞 K) K :=
  (relativeGlobalWeilToIdeleClass K K).comp
    (Algebra.ofId K (SeparableClosure K)).globalWeilToRelative

variable {K}

section Relative

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- **The homomorphism `W_K → C_K` factors through `W_{L/K}`**, for every finite Galois extension
`L/K` with an embedding `ι : L → Kˢ`. -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative (w : GlobalWeilGroup K) :
    relativeGlobalWeilToIdeleClass K L (ι.globalWeilToRelative w) = globalWeilToIdeleClass K w := by
  have h := (ι.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative
    (Algebra.ofId K L)).map_eq (M := IdeleClassGroup (𝓞 K) K)
      (relativeGlobalWeilToIdeleClass K K : RelativeGlobalWeilGroup K K →* _) w
  have hι : ι.comp (Algebra.ofId K L) = Algebra.ofId K (SeparableClosure K) :=
    Subsingleton.elim _ _
  rw [hι, MonoidHom.coe_ofClass] at h
  rw [← (Algebra.ofId K L).relativeGlobalWeilToIdeleClass_relativeGlobalWeilTransition, h,
    globalWeilToIdeleClass, ContinuousMonoidHom.coe_comp, Function.comp_apply]

/-- If the image of `w ∈ W_K` in `W_{L/K}` is the idele class `c` of `L`, then the image of `w` in
the idele class group of `K` is the norm of `c`. -/
theorem _root_.AlgHom.globalWeilToIdeleClass_eq_ideleClassNormMap {w : GlobalWeilGroup K}
    {c : IdeleClassGroup (𝓞 L) L}
    (h : ι.globalWeilToRelative w = (relativeGlobalWeilExtension K L).inl c) :
    globalWeilToIdeleClass K w = ideleClassNormMap K L c := by
  rw [← ι.relativeGlobalWeilToIdeleClass_globalWeilToRelative, h,
    relativeGlobalWeilToIdeleClass_inl]

end Relative

variable (K)

/-- **The homomorphism `W_K → C_K` is an open quotient map.** In particular it is surjective. -/
theorem isOpenQuotientMap_globalWeilToIdeleClass :
    IsOpenQuotientMap (globalWeilToIdeleClass K) := by
  have h := (Algebra.ofId K (SeparableClosure K)).isOpenQuotientMap_globalWeilToRelative
  rw [globalWeilToIdeleClass, ContinuousMonoidHom.coe_comp]
  exact (isOpenQuotientMap_relativeGlobalWeilToIdeleClass K K).comp h

/-- **The kernel of `W_K → C_K` is the closure of the commutator subgroup** of `W_K`. -/
theorem ker_globalWeilToIdeleClass :
    (globalWeilToIdeleClass K : GlobalWeilGroup K →* IdeleClassGroup (𝓞 K) K).ker =
      (commutator (GlobalWeilGroup K)).topologicalClosure := by
  refine le_antisymm (fun w hw ↦ mem_closure_iff_nhds_one.2 fun U hU ↦ ?_)
    ((globalWeilToIdeleClass K).topologicalClosure_commutator_le_ker
      (M := IdeleClassGroup (𝓞 K) K))
  -- Choose `L` such that `U` contains the kernel of `W_K → W_{L/K}`. The image of `w` in `W_{L/K}`
  -- is in the commutator subgroup, which is the image of the commutator subgroup of `W_K`.
  obtain ⟨L, hL⟩ := exists_ker_globalWeilToRelative_subset K hU
  let p := L.toIntermediateField.val.globalWeilToRelative
  have hp : Function.Surjective (p : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L) :=
    (AlgHom.isOpenQuotientMap_globalWeilToRelative _).surjective
  have hpw : p w ∈ (commutator (GlobalWeilGroup K)).map
      (p : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L) := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.2 hp, ← commutator_def,
      ← ker_relativeGlobalWeilToIdeleClass, MonoidHom.mem_ker, MonoidHom.coe_ofClass,
      AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative]
    rwa [MonoidHom.mem_ker, MonoidHom.coe_ofClass] at hw
  obtain ⟨y, hy, hyw⟩ := hpw
  refine ⟨y, hy, hL ?_⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_div, hyw, MonoidHom.coe_ofClass, div_self']

/-! ### The topological abelianization -/

/-- **The topological abelianization of the global Weil group is the idele class group.** The
isomorphism is induced by `globalWeilToIdeleClass K`. -/
def globalWeilTopologicalAbelianizationEquiv :
    TopologicalAbelianization (GlobalWeilGroup K) ≃ₜ* IdeleClassGroup (𝓞 K) K :=
  TopologicalAbelianization.equivOfIsQuotientMap (A := IdeleClassGroup (𝓞 K) K)
    (globalWeilToIdeleClass K) (isOpenQuotientMap_globalWeilToIdeleClass K).isQuotientMap
    (ker_globalWeilToIdeleClass K).le

variable {K}

/-- The isomorphism from the topological abelianization sends the class of `w` to its image in the
idele class group. -/
@[simp]
theorem globalWeilTopologicalAbelianizationEquiv_mk (w : GlobalWeilGroup K) :
    globalWeilTopologicalAbelianizationEquiv K
      (w : TopologicalAbelianization (GlobalWeilGroup K)) = globalWeilToIdeleClass K w := by
  simp [globalWeilTopologicalAbelianizationEquiv]

/-- The inverse isomorphism sends the image of `w` in the idele class group to the class of `w`. -/
@[simp]
theorem globalWeilTopologicalAbelianizationEquiv_symm_apply (w : GlobalWeilGroup K) :
    (globalWeilTopologicalAbelianizationEquiv K).symm (globalWeilToIdeleClass K w) = w := by
  rw [ContinuousMulEquiv.symm_apply_eq, globalWeilTopologicalAbelianizationEquiv_mk]

/-- **The isomorphisms of `W_K` and of `W_{L/K}` with `C_K` are compatible**: the isomorphism of
`W_K` is the map of topological abelianizations induced by `W_K → W_{L/K}` followed by the
isomorphism of `W_{L/K}`. -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilTopologicalAbelianizationEquiv_map_globalWeilToRelative
    {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (x : TopologicalAbelianization (GlobalWeilGroup K)) :
    relativeGlobalWeilTopologicalAbelianizationEquiv K L
      (TopologicalAbelianization.map (ι.globalWeilToRelative : _ →* _)
        (map_continuous ι.globalWeilToRelative) x) =
      globalWeilTopologicalAbelianizationEquiv K x := by
  induction x using QuotientGroup.induction_on with | H w => ?_
  rw [TopologicalAbelianization.map_mk, relativeGlobalWeilTopologicalAbelianizationEquiv_mk,
    globalWeilTopologicalAbelianizationEquiv_mk, MonoidHom.coe_ofClass,
    ι.relativeGlobalWeilToIdeleClass_globalWeilToRelative]

/-! ### Compatibility with the Artin maps -/

/-- **The global Weil group recovers the Artin map of `L/K`**: the global Artin symbol in
`Gal(L/K)^ab` of the image of `w ∈ W_K` in `C_K` is the class of the restriction to `L` of the image
of `w` in the absolute Galois group. -/
@[simp]
theorem _root_.AlgHom.globalArtinMap_globalWeilToIdeleClass {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) (w : GlobalWeilGroup K) :
    globalArtinMap K L ι (.ofMul (globalWeilToIdeleClass K w)) =
      .ofMul (Group.Abelianization.of (ι.restrictNormalHom (globalWeilToAbsolute K w))) := by
  rw [← ι.relativeGlobalWeilToIdeleClass_globalWeilToRelative,
    globalArtinMap_relativeGlobalWeilToIdeleClass, ι.rightHom_globalWeilToRelative]

/-- **The global Weil group recovers the absolute Artin map**: the Artin symbol in the topological
abelianization of the absolute Galois group of the image of `w ∈ W_K` in `C_K` is the class of the
image of `w` in the absolute Galois group. -/
@[simp]
theorem absoluteGlobalArtinMap_globalWeilToIdeleClass (w : GlobalWeilGroup K) :
    absoluteGlobalArtinMap K (globalWeilToIdeleClass K w) =
      (globalWeilToAbsoluteGaloisGroup K w : Field.absoluteGaloisGroupAbelianization K) := by
  refine eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  have := NumberField.of_module_finite K L
  rw [decompositionRestrict_absoluteGlobalArtinMap_apply,
    AlgHom.globalArtinMap_globalWeilToIdeleClass, toMul_ofMul,
    decompositionRestrict_mk_eq_restrictNormalHom_separableClosure IsSepClosed.lift,
    absoluteGaloisGroupRestrictEquiv_globalWeilToAbsoluteGaloisGroup]

/-! ### Quasicharacters -/

section Quasicharacter

variable (K) (A : Type*) [CommMonoid A] [TopologicalSpace A] [ContinuousMul A] [T1Space A]

/-- **Quasicharacters of the global Weil group.** Composition with `W_K → C_K` is a multiplicative
equivalence from the continuous homomorphisms `C_K → A` to the continuous homomorphisms `W_K → A`,
for every commutative `T1` topological monoid `A`. For `A = ℂˣ` it is an isomorphism of groups whose
source is the group of Hecke characters of `K`. -/
def globalWeilHomEquiv : (IdeleClassGroup (𝓞 K) K →ₜ* A) ≃* (GlobalWeilGroup K →ₜ* A) :=
  ContinuousMonoidHom.homMulEquivOfKerLeTopologicalClosureCommutator (globalWeilToIdeleClass K)
    (isOpenQuotientMap_globalWeilToIdeleClass K).isQuotientMap (ker_globalWeilToIdeleClass K).le

variable {K A}

/-- The quasicharacter of `χ` is `χ` composed with `W_K → C_K`. -/
@[simp]
theorem globalWeilHomEquiv_apply (χ : IdeleClassGroup (𝓞 K) K →ₜ* A) (w : GlobalWeilGroup K) :
    globalWeilHomEquiv K A χ w = χ (globalWeilToIdeleClass K w) := by
  simp [globalWeilHomEquiv]

/-- The homomorphism `C_K → A` attached to `ψ : W_K → A` takes the value `ψ w` at the image of
`w`. -/
@[simp]
theorem globalWeilHomEquiv_symm_apply (ψ : GlobalWeilGroup K →ₜ* A) (w : GlobalWeilGroup K) :
    (globalWeilHomEquiv K A).symm ψ (globalWeilToIdeleClass K w) = ψ w := by
  rw [← globalWeilHomEquiv_apply, MulEquiv.apply_symm_apply]

section Relative

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- **The quasicharacter of `χ` on `W_K` is inflated from `W_{L/K}`**, for every finite Galois
extension `L/K`: it is `W_K → W_{L/K}` followed by the quasicharacter of `χ` on `W_{L/K}`. -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilHomEquiv_comp_globalWeilToRelative
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* A) :
    (relativeGlobalWeilHomEquiv K L A χ).comp ι.globalWeilToRelative = globalWeilHomEquiv K A χ :=
  ContinuousMonoidHom.ext fun w ↦ by simp

/-- **Inflation does not change the attached homomorphism on `C_K`**: `ψ : W_{L/K} → A` and its
composite with `W_K → W_{L/K}` correspond to the same homomorphism `C_K → A`. -/
@[simp]
theorem _root_.AlgHom.globalWeilHomEquiv_symm_comp_globalWeilToRelative
    (ψ : RelativeGlobalWeilGroup K L →ₜ* A) :
    (globalWeilHomEquiv K A).symm (ψ.comp ι.globalWeilToRelative) =
      (relativeGlobalWeilHomEquiv K L A).symm ψ := by
  rw [MulEquiv.symm_apply_eq, ← ι.relativeGlobalWeilHomEquiv_comp_globalWeilToRelative,
    MulEquiv.apply_symm_apply]

/-- **Norm quasicharacters.** The quasicharacter of `W_K` attached to the Hecke character `|·| ^ s`
sends `w` to `‖w‖ ^ (-s)`, where the norm of `w` is computed in any relative Weil group
`W_{L/K}`. -/
theorem _root_.AlgHom.globalWeilHomEquiv_normPow_apply (s : ℂ) (w : GlobalWeilGroup K) :
    globalWeilHomEquiv K ℂˣ (HeckeCharacter.normPow K s) w =
      relativeGlobalWeilNormPow K L (-s) (ι.globalWeilToRelative w) := by
  rw [← ι.relativeGlobalWeilHomEquiv_comp_globalWeilToRelative, relativeGlobalWeilHomEquiv_normPow,
    ContinuousMonoidHom.coe_comp, Function.comp_apply]

end Relative

/-- **The Hecke character `|·| ^ s` corresponds to the norm quasicharacter `‖·‖ ^ (-s)`** of `W_K`.
The sign comes from the normalization of the norm of `W_K`, which is `|c|⁻¹` at an element with
image `c` in `C_K`. -/
@[simp]
theorem globalWeilHomEquiv_normPow (s : ℂ) :
    globalWeilHomEquiv K ℂˣ (HeckeCharacter.normPow K s) = globalWeilNormPow K (-s) :=
  ContinuousMonoidHom.ext fun w ↦ by
    rw [(Algebra.ofId K (SeparableClosure K)).globalWeilHomEquiv_normPow_apply,
      AlgHom.relativeGlobalWeilNormPow_globalWeilToRelative]

/-- **The Hecke character of the norm quasicharacter**: `‖·‖ ^ s` on `W_K` corresponds to the Hecke
character `|·| ^ (-s)` of `K`. -/
@[simp]
theorem globalWeilHomEquiv_symm_globalWeilNormPow (s : ℂ) :
    (globalWeilHomEquiv K ℂˣ).symm (globalWeilNormPow K s) = HeckeCharacter.normPow K (-s) := by
  rw [MulEquiv.symm_apply_eq, globalWeilHomEquiv_normPow, neg_neg]

/-- **Characters of the absolute Galois group on the Weil group.** The idele class character that
the arithmetic Artin map attaches to a character `χ` of the absolute Galois group takes at the image
of `w ∈ W_K` in `C_K` the value of `χ` at the image of `w` in the absolute Galois group. -/
@[simp]
theorem _root_.ContinuousMonoidHom.ideleClassCharacter_globalWeilToIdeleClass {A : Type*}
    [CommGroup A] [TopologicalSpace A] [T1Space A] (χ : Field.absoluteGaloisGroup K →ₜ* A)
    (w : GlobalWeilGroup K) :
    χ.ideleClassCharacter (globalWeilToIdeleClass K w) =
      χ (globalWeilToAbsoluteGaloisGroup K w) :=
  χ.ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap
    (absoluteGlobalArtinMap_globalWeilToIdeleClass w).symm

/-- **The quasicharacter of a Hecke character `ψ` comes from the absolute Galois group exactly when
`ψ` has finite order.** -/
theorem exists_comp_globalWeilToAbsolute_eq_globalWeilHomEquiv_iff {ψ : HeckeCharacter K} :
    (∃ χ : AbsoluteGaloisGroup K →ₜ* ℂˣ,
      χ.comp (globalWeilToAbsolute K) = globalWeilHomEquiv K ℂˣ ψ) ↔ ψ.IsFiniteOrder := by
  let e := absoluteGaloisGroupRestrictEquiv K
  rw [HeckeCharacter.isFiniteOrder_iff_mem_range_ideleClassCharacter]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨χ.comp e.toContinuousMonoidHom, (globalWeilHomEquiv K ℂˣ).injective ?_⟩
    rw [← hχ]
    exact ContinuousMonoidHom.ext fun w ↦ by simp [e]
  · rintro ⟨χ, rfl⟩
    exact ⟨χ.comp e.symm.toContinuousMonoidHom, ContinuousMonoidHom.ext fun w ↦ by
      simp [e, globalWeilToAbsoluteGaloisGroup_apply]⟩

end Quasicharacter

end TauCeti.ClassFieldTheory
