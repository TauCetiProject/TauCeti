/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.ClosedCommutator
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IntermediateField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Subgroup
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.TopologicalAbelianization
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IdentityComponent

/-!
# The global Weil group of a finite extension

Let `E/K` be a finite extension of number fields. This file constructs the continuous homomorphism
`W_E → W_K` of global Weil groups, along which representations of `W_K` are restricted to `W_E`. As
for the absolute Galois groups, it depends on an embedding `τ : Kˢ → Eˢ` of the separable closures
over `K`.

Let `L ⊇ E` be a finite Galois extension of `K`, with embeddings `ι : L → Kˢ` over `K` and
`κ : L → Eˢ` over `E` such that `τ ∘ ι = κ`. The homomorphism `W_E → W_K` induces the inclusion
`W_{L/E} → W_{L/K}` of relative Weil groups, up to conjugation by an element of `C_L`. Since such
`L` are cofinal among the finite Galois extensions of `K`, the universal property of `W_K` shows
that the homomorphism exists, and that it is unique up to conjugation by an element of `W_K` with
trivial image in the absolute Galois group.

The homomorphism lies over `Gal(Eˢ/E) → Gal(Kˢ/K)`. It is an open embedding, and its image is the
inverse image of `Gal(Eˢ/E)`, a subgroup of index `[E:K]`. On idele classes it corresponds to the
norm `N_{E/K} : C_E → C_K`, so that the restriction to `W_E` of the quasicharacter of a Hecke
character `χ` of `K` is the quasicharacter of the base change of `χ` to `E`.

## Main definitions

* `AlgHom.globalWeilInclusion τ`: the homomorphism `W_E → W_K` for an embedding `τ : Kˢ → Eˢ`
  over `K`.

## Main results

* `TauCeti.ClassFieldTheory.isKerConj_globalWeilToRelative_globalWeilInclusion`: it induces the
  inclusions `W_{L/E} → W_{L/K}`, up to conjugation by `C_L`.
* `AlgHom.exists_eq_conj_globalWeilInclusion_of_forall_isKerConj`: this property determines it up
  to conjugation.
* `AlgHom.globalWeilToAbsolute_globalWeilInclusion`: it lies over the map of absolute Galois groups.
* `AlgHom.isOpenEmbedding_globalWeilInclusion`, `AlgHom.range_globalWeilInclusion`,
  `AlgHom.index_range_globalWeilInclusion`: it is an open embedding onto the inverse image of
  `Gal(Eˢ/E)`, which has index `[E:K]`.
* `TauCeti.ClassFieldTheory.range_globalWeilInclusion_eq_globalWeilSubgroup`: its image is the
  subgroup `IntermediateField.globalWeilSubgroup` of the image of `E` in `Kˢ`.
* `AlgHom.existsUnique_globalWeilInclusion_comp_eq`: a continuous homomorphism to `W_K` with values
  over `Gal(Eˢ/E)` factors uniquely through it.
* `AlgHom.globalWeilToIdeleClass_globalWeilInclusion`: on idele classes it is the norm
  `C_E → C_K`.
* `TauCeti.ClassFieldTheory.globalWeilToRelative_globalWeilInclusion`,
  `TauCeti.ClassFieldTheory.globalWeilToIdeleClass_mk_globalWeilInclusion`: for `E/K` Galois, the
  maps to `C_E` from `W_E` and from the subgroup of `W_K` attached to `E` agree.
* `AlgHom.globalWeilHomEquiv_comp_globalWeilInclusion`,
  `AlgHom.globalWeilHomEquiv_globalWeilInclusion_eq_baseChange`: on homomorphisms to commutative
  monoids it is composition with the norm, and on quasicharacters base change of Hecke characters.
* `AlgHom.globalWeilAbsNorm_globalWeilInclusion`, `AlgHom.globalWeilNormPow_globalWeilInclusion`:
  it preserves the norm and the norm quasicharacters.
* `TauCeti.ClassFieldTheory.exists_globalWeilInclusion_id_eq_conj`,
  `AlgHom.exists_globalWeilInclusion_comp_eq_conj`: for `τ = id`, so that `E = K`, it is the
  conjugation by an element with trivial image in the absolute Galois group, and it is compatible in
  towers up to such a conjugation.
* `AlgHom.exists_globalWeilInclusion_eq_conj`: a change of `τ` is a conjugation by an element of
  `W_K`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields TauCeti.GroupExtension Topology

namespace TauCeti.ClassFieldTheory

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-! ### The construction -/

section Construction

variable (τ : SeparableClosure K →ₐ[K] SeparableClosure E)

variable {L M : Type} [Field L] [NumberField L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
  [IsGalois K L] [IsGalois E L] [Field M] [NumberField M] [Algebra K M] [Algebra E M]
  [IsScalarTower K E M] [IsGalois K M] [IsGalois E M]

/-- The homomorphisms `W_E → W_{L/E} → W_{L/K}` are compatible with the transition maps, up to
conjugation. -/
private theorem isKerConj_transition (κ : M →ₐ[E] SeparableClosure E) (j : L →ₐ[E] M) :
    (relativeGlobalWeilExtension K L).IsKerConj
      (fun w ↦ (j.restrictScalars K).relativeGlobalWeilTransition
        (relativeGlobalWeilInclusion K E M (κ.globalWeilToRelative w)))
      fun w ↦ relativeGlobalWeilInclusion K E L ((κ.comp j).globalWeilToRelative w) := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower E L M := .of_algHom j
  have : IsScalarTower K L M := .of_algHom (j.restrictScalars K)
  have hK : IsScalarTower.toAlgHom K L M = j.restrictScalars K := AlgHom.ext fun _ ↦ rfl
  have hE : IsScalarTower.toAlgHom E L M = j := AlgHom.ext fun _ ↦ rfl
  have h₁ := isKerConj_relativeGlobalWeilTransition_relativeGlobalWeilInclusion K E L M
  have h₂ := κ.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative j
  rw [← AlgHom.relativeGlobalWeilTransition_toAlgHom, hK,
    ← AlgHom.relativeGlobalWeilTransition_toAlgHom, hE] at h₁
  exact (h₁.comp κ.globalWeilToRelative).trans h₂.relativeGlobalWeilInclusion

variable {ι : L →ₐ[K] SeparableClosure K} {κ : L →ₐ[E] SeparableClosure E}
  {ι' : M →ₐ[K] SeparableClosure K} {κ' : M →ₐ[E] SeparableClosure E}

variable {τ} in
/-- The homomorphism `W_E → W_{L/E} → W_{L/K} → W_{F/K}` does not depend on the choice of `L`, up to
conjugation. -/
private theorem isKerConj_of_comp_eq {F : Type} [Field F] [NumberField F] [Algebra K F]
    [IsGalois K F]
    (hκ : ∀ x, τ (ι x) = κ x) (hκ' : ∀ x, τ (ι' x) = κ' x) {k : F →ₐ[K] L} {k' : F →ₐ[K] M}
    (h : ι.comp k = ι'.comp k') :
    (relativeGlobalWeilExtension K F).IsKerConj
      (fun w ↦ k.relativeGlobalWeilTransition
        (relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w)))
      fun w ↦ k'.relativeGlobalWeilTransition
        (relativeGlobalWeilInclusion K E M (κ'.globalWeilToRelative w)) := by
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K ι'.fieldRange := ι'.equivFieldRange.toLinearEquiv.finiteDimensional
  -- Both are the homomorphism through a common larger field `N`.
  obtain ⟨N, ν, l, _, hν, hl⟩ :=
    τ.exists_finiteGaloisIntermediateField_comp_eq_val (ι.fieldRange ⊔ ι'.fieldRange)
  have hN : ι.fieldRange ⊔ ι'.fieldRange ≤ ν.fieldRange :=
    fun x hx ↦ ⟨l ⟨x, hx⟩, DFunLike.congr_fun hl ⟨x, hx⟩⟩
  let θ (w : GlobalWeilGroup E) :=
    relativeGlobalWeilInclusion K E N (N.toIntermediateField.val.globalWeilToRelative w)
  have key {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
      [IsGalois K L] [IsGalois E L] {ι : L →ₐ[K] SeparableClosure K}
      {κ : L →ₐ[E] SeparableClosure E}
      (hκ : ∀ x, τ (ι x) = κ x) (hι : ι.fieldRange ≤ ν.fieldRange) (k : F →ₐ[K] L) :
      ∃ i : F →ₐ[K] N, ν.comp i = ι.comp k ∧ (relativeGlobalWeilExtension K F).IsKerConj
        (fun w ↦ k.relativeGlobalWeilTransition
          (relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w)))
        fun w ↦ i.relativeGlobalWeilTransition (θ w) := by
    -- `L` embeds into `N` over `E`.
    obtain ⟨j, rfl⟩ := (AlgHom.range_comp_left_of_injective N.toIntermediateField.val
      N.toIntermediateField.val.injective).ge fun x ↦ by
        obtain ⟨y, hy⟩ := hι ⟨x, rfl⟩
        exact ⟨y, (hν y).symm.trans ((congrArg τ hy).trans (hκ x))⟩
    refine ⟨(j.restrictScalars K).comp k, AlgHom.ext fun x ↦ τ.injective ?_, ?_⟩
    · exact (hν _).trans (hκ (k x)).symm
    · exact ((isKerConj_transition (K := K)
        N.toIntermediateField.val j).relativeGlobalWeilTransition k).symm.trans <|
          (k.isKerConj_relativeGlobalWeilTransition_comp (j.restrictScalars K)).comp θ
  obtain ⟨i, hi, h₁⟩ := key hκ (le_sup_left.trans hN) k
  obtain ⟨i', hi', h₂⟩ := key hκ' (le_sup_right.trans hN) k'
  obtain rfl : i = i' := AlgHom.ext fun x ↦ ν.injective <|
    DFunLike.congr_fun (hi.trans (h.trans hi'.symm)) x
  exact h₁.trans h₂.symm

private theorem exists_globalWeilInclusion :
    ∃ φ : GlobalWeilGroup E →ₜ* GlobalWeilGroup K,
      ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
        [IsGalois K L] [IsGalois E L] (ι : L →ₐ[K] SeparableClosure K)
        (κ : L →ₐ[E] SeparableClosure E), (∀ x, τ (ι x) = κ x) →
        (relativeGlobalWeilExtension K L).IsKerConj (fun w ↦ ι.globalWeilToRelative (φ w))
          fun w ↦ relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w) := by
  choose N ν k _ hν hk using fun F : FiniteGaloisIntermediateField K (SeparableClosure K) ↦
    τ.exists_finiteGaloisIntermediateField_comp_eq_val F.toIntermediateField
  obtain ⟨φ, hφ⟩ := exists_forall_isKerConj_globalWeilToRelative
    (fun F ↦ (k F).relativeGlobalWeilTransition.comp
      ((relativeGlobalWeilInclusion K E (N F)).comp
        (N F).toIntermediateField.val.globalWeilToRelative))
    fun F F' h ↦
      (((IntermediateField.inclusion h).isKerConj_relativeGlobalWeilTransition_comp (k F')).comp
        fun w ↦ relativeGlobalWeilInclusion K E (N F')
          ((N F').toIntermediateField.val.globalWeilToRelative w)).trans <|
        isKerConj_of_comp_eq (hν F') (hν F) <| AlgHom.ext fun x ↦
          (DFunLike.congr_fun (hk F') _).trans (DFunLike.congr_fun (hk F) x).symm
  refine ⟨φ, fun L _ _ _ _ _ _ _ ι κ' hκ' ↦ ?_⟩
  -- Compare with the image `F` of `ι`, for which this holds by construction.
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois K ι.fieldRange := .of_algEquiv ι.equivFieldRange
  obtain ⟨F, hF⟩ : ∃ F : FiniteGaloisIntermediateField K (SeparableClosure K),
      F.toIntermediateField = ι.fieldRange := ⟨{ ι.fieldRange with }, rfl⟩
  let i : L →ₐ[K] F := (IntermediateField.inclusion hF.ge).comp ι.equivFieldRange.toAlgHom
  have h₁ :=
    F.toIntermediateField.val.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative i
  have h₂ := (hφ F).relativeGlobalWeilTransition i
  have h₃ := (i.isKerConj_relativeGlobalWeilTransition_comp (k F)).comp fun w ↦
      relativeGlobalWeilInclusion K E (N F) ((N F).toIntermediateField.val.globalWeilToRelative w)
  have h₄ := isKerConj_of_comp_eq (κ := (N F).toIntermediateField.val) (k := (k F).comp i)
    (k' := AlgHom.id K L) (hν F) hκ' <| AlgHom.ext fun x ↦ DFunLike.congr_fun (hk F) (i x)
  have h₅ := (AlgHom.isKerConj_relativeGlobalWeilTransition_id K L).comp fun w ↦
      relativeGlobalWeilInclusion K E L (κ'.globalWeilToRelative w)
  exact (h₁.symm.comp φ).trans (h₂.trans (h₃.trans (h₄.trans h₅)))

/-- **The homomorphism `W_E → W_K`** from the global Weil group of a finite extension `E` of `K`,
for an embedding `τ : Kˢ → Eˢ` over `K`. It is a continuous homomorphism that induces the inclusions
`W_{L/E} → W_{L/K}` up to conjugation
(`isKerConj_globalWeilToRelative_globalWeilInclusion`). It is a choice, unique up to
conjugation by an element of `W_K` with trivial image in the absolute Galois group
(`AlgHom.exists_eq_conj_globalWeilInclusion_of_forall_isKerConj`). -/
def _root_.AlgHom.globalWeilInclusion : GlobalWeilGroup E →ₜ* GlobalWeilGroup K :=
  (exists_globalWeilInclusion τ).choose

variable {τ}

/-- **The homomorphism `W_E → W_K` induces the inclusions `W_{L/E} → W_{L/K}`**, up to conjugation
by an element of `C_L`. Here `L ⊇ E` is a finite Galois extension of `K`, with embeddings
`ι : L → Kˢ` and `κ : L → Eˢ` that correspond to each other under `τ`. -/
theorem isKerConj_globalWeilToRelative_globalWeilInclusion (hκ : ∀ x, τ (ι x) = κ x) :
    (relativeGlobalWeilExtension K L).IsKerConj
      (fun w ↦ ι.globalWeilToRelative (τ.globalWeilInclusion w))
      fun w ↦ relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w) :=
  (exists_globalWeilInclusion τ).choose_spec L ι κ hκ

variable (τ) in
/-- **Uniqueness of the homomorphism `W_E → W_K`.** A map `φ : W_E → W_K` that induces the
inclusions `W_{N/E} → W_{N/K}` up to conjugation by the `C_N`, for the finite Galois extensions `N`
of `E` in `Eˢ` that are Galois over `K`, is the conjugate of `τ.globalWeilInclusion` by an element
of `W_K` with trivial image in the absolute Galois group. -/
theorem _root_.AlgHom.exists_eq_conj_globalWeilInclusion_of_forall_isKerConj
    {φ : GlobalWeilGroup E → GlobalWeilGroup K}
    (hφ : ∀ (N : FiniteGaloisIntermediateField E (SeparableClosure E)) [IsGalois K N]
      (ι : N →ₐ[K] SeparableClosure K), (∀ x, τ (ι x) = x) →
        (relativeGlobalWeilExtension K N).IsKerConj (fun w ↦ ι.globalWeilToRelative (φ w)) fun w ↦
          relativeGlobalWeilInclusion K E N
            (N.toIntermediateField.val.globalWeilToRelative w)) :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ w, φ w = z * τ.globalWeilInclusion w * z⁻¹ := by
  refine exists_eq_conj_of_forall_isKerConj_globalWeilToRelative fun F ↦ ?_
  obtain ⟨N, ν, k, _, hν, hk⟩ :=
    τ.exists_finiteGaloisIntermediateField_comp_eq_val F.toIntermediateField
  have h := (hφ N ν hν).trans
    (isKerConj_globalWeilToRelative_globalWeilInclusion (κ := N.toIntermediateField.val) hν).symm
  -- The maps to `W_{F/K}` factor through `W_{N/K}`, up to conjugation.
  have hF := ν.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative k
  rw [hk] at hF
  exact (hF.symm.comp φ).trans <|
    (h.relativeGlobalWeilTransition k).trans (hF.comp τ.globalWeilInclusion)

/-! ### The map of absolute Galois groups -/

private theorem rightHom_globalWeilToRelative_globalWeilInclusion (hκ : ∀ x, τ (ι x) = κ x)
    (w : GlobalWeilGroup E) :
    (relativeGlobalWeilExtension K L).rightHom (ι.globalWeilToRelative (τ.globalWeilInclusion w)) =
      AlgEquiv.restrictScalarsHom K (κ.restrictNormalHom (globalWeilToAbsolute E w)) := by
  rw [(isKerConj_globalWeilToRelative_globalWeilInclusion hκ).rightHom_eq,
    rightHom_relativeGlobalWeilInclusion, AlgHom.rightHom_globalWeilToRelative,
    AlgEquiv.restrictScalarsHom_apply]

variable (τ) in
/-- **The homomorphism `W_E → W_K` lies over the map of absolute Galois groups**
`Gal(Eˢ/E) → Gal(Kˢ/K)` along `τ`. -/
@[simp]
theorem _root_.AlgHom.globalWeilToAbsolute_globalWeilInclusion (w : GlobalWeilGroup E) :
    globalWeilToAbsolute K (τ.globalWeilInclusion w) =
      absoluteGaloisGroupMap τ (globalWeilToAbsolute E w) := by
  refine inv_mul_eq_one.1 (TauCeti.eq_one_of_forall_restrictNormalHom_eq_one fun F ↦ ?_)
  obtain ⟨N, ν, k, _, hν, hk⟩ :=
    τ.exists_finiteGaloisIntermediateField_comp_eq_val F.toIntermediateField
  -- Both sides have the same image in `Gal(N/K)`, and hence in `Gal(F/K)`.
  have hN : ν.restrictNormalHom (globalWeilToAbsolute K (τ.globalWeilInclusion w)) =
      ν.restrictNormalHom (absoluteGaloisGroupMap τ (globalWeilToAbsolute E w)) := by
    let κ := N.toIntermediateField.val
    rw [ν.restrictNormalHom_absoluteGaloisGroupMap (κ := κ) hν,
      ← rightHom_globalWeilToRelative_globalWeilInclusion (κ := κ) hν,
      AlgHom.rightHom_globalWeilToRelative]
  rw [← IntermediateField.restrictNormalHom_val, ← hk, ← AlgHom.restrictNormalHom_restrictNormalHom,
    map_mul, map_inv, hN, inv_mul_cancel, map_one]

/-! ### The topology and the image -/

variable (τ) in
/-- The homomorphism `W_E → W_K` is a proper map. -/
theorem _root_.AlgHom.isProperMap_globalWeilInclusion : IsProperMap τ.globalWeilInclusion := by
  obtain ⟨N, ι, -, _, hι, -⟩ := τ.exists_finiteGaloisIntermediateField_comp_eq_val ⊥
  let κ := N.toIntermediateField.val
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 <|
    isKerConj_globalWeilToRelative_globalWeilInclusion (κ := κ) hι
  have ho := isOpenEmbedding_relativeGlobalWeilInclusion K E N
  -- The image of `W_{N/E}` in `W_{N/K}` is closed, because it is an open subgroup.
  have hcl : IsClosedEmbedding (relativeGlobalWeilInclusion K E N) :=
    ⟨ho.isEmbedding, Subgroup.isClosed_of_isOpen (relativeGlobalWeilInclusion K E N :
      RelativeGlobalWeilGroup E N →* RelativeGlobalWeilGroup K N).range ho.isOpen_range⟩
  refine isProperMap_of_comp_of_t2 (map_continuous τ.globalWeilInclusion)
    (map_continuous ι.globalWeilToRelative) ?_
  rw [show ι.globalWeilToRelative ∘ τ.globalWeilInclusion = _ from funext hc]
  exact ((Homeomorph.mulRight _).isProperMap.comp (Homeomorph.mulLeft _).isProperMap).comp
    (hcl.isProperMap.comp κ.isProperMap_globalWeilToRelative)

variable (τ) in
/-- The homomorphism `W_E → W_K` is injective. -/
theorem _root_.AlgHom.globalWeilInclusion_injective : Function.Injective τ.globalWeilInclusion := by
  refine (injective_iff_map_eq_one _).2 fun w hw ↦
    eq_one_of_forall_globalWeilToRelative_eq_one E fun F ↦ ?_
  have : FiniteDimensional K (F.toIntermediateField.restrictScalars K) :=
    Module.Finite.trans (R := K) E F
  have : Algebra.IsAlgebraic K (SeparableClosure E) := .trans K E _
  -- `F` lies in a finite Galois extension `N` of `E` that is Galois over `K`.
  obtain ⟨N, _, hFN⟩ :=
    (F.toIntermediateField.restrictScalars K).exists_finiteGaloisIntermediateField_isGalois_ge E
  replace hFN := (IntermediateField.restrictScalars_le_iff K).1 hFN
  let κ := N.toIntermediateField.val
  obtain ⟨ι, hι⟩ := τ.exists_comp_eq_of_isSepClosed_of_isSeparable (κ.restrictScalars K)
  have hN : κ.globalWeilToRelative w = 1 :=
    (map_eq_one_iff _ (relativeGlobalWeilInclusion_injective K E N)).1 <|
      ((isKerConj_globalWeilToRelative_globalWeilInclusion fun x ↦
        DFunLike.congr_fun hι x).eq_one_iff w).1 <| by rw [hw, map_one]
  exact ((κ.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative
    (IntermediateField.inclusion hFN)).eq_one_iff w).1 (by rw [hN, map_one])

/-- **The image of `W_E` in `W_K` is the subgroup attached to `E`**, as an intermediate field of
`Kˢ/K` along the embedding `σ : E → Kˢ` that corresponds under `τ` to the inclusion `E ⊆ Eˢ`. -/
theorem range_globalWeilInclusion_eq_globalWeilSubgroup {σ : E →ₐ[K] SeparableClosure K}
    (hσ : ∀ x, τ (σ x) = algebraMap E _ x) :
    (τ.globalWeilInclusion : GlobalWeilGroup E →* GlobalWeilGroup K).range =
      σ.fieldRange.globalWeilSubgroup := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨w, rfl⟩
    rw [IntermediateField.mem_globalWeilSubgroup_iff, MonoidHom.coe_ofClass,
      τ.globalWeilToAbsolute_globalWeilInclusion]
    exact (τ.range_absoluteGaloisGroupMap_eq_fixingSubgroup hσ).le ⟨_, rfl⟩
  -- The image is closed, so it is enough to approximate `x` by elements of the image.
  have hcl : IsClosed (Set.range τ.globalWeilInclusion) :=
    τ.isProperMap_globalWeilInclusion.isClosedMap.isClosed_range
  refine hcl.closure_eq.le (mem_closure_iff_nhds_one.2 fun U hU ↦ ?_)
  obtain ⟨F, hF⟩ := exists_ker_globalWeilToRelative_subset K hU
  obtain ⟨N, ν, k, _, hν, hk⟩ :=
    τ.exists_finiteGaloisIntermediateField_comp_eq_val F.toIntermediateField
  let μ := N.toIntermediateField.val
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 <|
    isKerConj_globalWeilToRelative_globalWeilInclusion (κ := μ) hν
  let C := (relativeGlobalWeilExtension K N).inl c
  have hC : C ∈ (relativeGlobalWeilInclusion K E N :
      RelativeGlobalWeilGroup E N →* RelativeGlobalWeilGroup K N).range :=
    ⟨_, relativeGlobalWeilInclusion_inl K E N c⟩
  -- The image of `x` in `W_{N/K}` lies in `W_{N/E}`, because `σ` is the restriction of `ν` to `E`.
  obtain rfl : ν.comp (IsScalarTower.toAlgHom K E N) = σ := AlgHom.ext fun y ↦
    τ.injective <| (hν (algebraMap E N y)).trans (hσ y).symm
  have hx' := (ν.comap_globalWeilToRelative_range_relativeGlobalWeilInclusion (E := E)).ge hx
  obtain ⟨y, hy⟩ := mul_mem (mul_mem (inv_mem hC) hx') hC
  obtain ⟨w, rfl⟩ := μ.isOpenQuotientMap_globalWeilToRelative.surjective y
  have hw : ν.globalWeilToRelative (τ.globalWeilInclusion w / x) = 1 := by
    rw [map_div, hc, div_eq_one]
    -- `hy` reads the homomorphisms as homomorphisms of groups.
    rw [show relativeGlobalWeilInclusion K E N (μ.globalWeilToRelative w) =
      C⁻¹ * ν.globalWeilToRelative x * C from hy]
    simp only [C]
    group
  refine ⟨_, ⟨w, rfl⟩, hF ?_⟩
  exact hk ▸ ((ν.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative k).eq_one_iff _).1
    (by rw [hw, map_one])

variable (τ) in
/-- **The image of `W_E` in `W_K`** is the inverse image of the image of `Gal(Eˢ/E)` in
`Gal(Kˢ/K)`. -/
theorem _root_.AlgHom.range_globalWeilInclusion :
    (τ.globalWeilInclusion : GlobalWeilGroup E →* GlobalWeilGroup K).range =
      (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup E →* AbsoluteGaloisGroup K).range.comap
        (globalWeilToAbsolute K : GlobalWeilGroup K →* AbsoluteGaloisGroup K) := by
  -- The embedding of `E` in `Kˢ` that corresponds under `τ` to the inclusion `E ⊆ Eˢ`.
  obtain ⟨σ, h⟩ := τ.exists_comp_eq_of_isSepClosed_of_isSeparable
    (IsScalarTower.toAlgHom K E (SeparableClosure E))
  have hσ (x : E) : τ (σ x) = algebraMap E _ x := DFunLike.congr_fun h x
  rw [range_globalWeilInclusion_eq_globalWeilSubgroup hσ,
    τ.range_absoluteGaloisGroupMap_eq_fixingSubgroup hσ]
  exact Subgroup.ext fun _ ↦ IntermediateField.mem_globalWeilSubgroup_iff

variable (τ) in
/-- The index of `W_E` in `W_K` is `[E:K]`. -/
theorem _root_.AlgHom.index_range_globalWeilInclusion :
    (τ.globalWeilInclusion : GlobalWeilGroup E →* GlobalWeilGroup K).range.index =
      Module.finrank K E := by
  -- The embedding of `E` in `Kˢ` that corresponds under `τ` to the inclusion `E ⊆ Eˢ`.
  obtain ⟨σ, h⟩ := τ.exists_comp_eq_of_isSepClosed_of_isSeparable
    (IsScalarTower.toAlgHom K E (SeparableClosure E))
  have hσ (x : E) : τ (σ x) = algebraMap E _ x := DFunLike.congr_fun h x
  rw [range_globalWeilInclusion_eq_globalWeilSubgroup hσ,
    IntermediateField.index_globalWeilSubgroup, σ.equivFieldRange.toLinearEquiv.finrank_eq]

variable (τ) in
/-- **`W_E` is an open subgroup of `W_K`**, with its own topology. -/
theorem _root_.AlgHom.isOpenEmbedding_globalWeilInclusion :
    IsOpenEmbedding τ.globalWeilInclusion := by
  have hc : IsClosedEmbedding τ.globalWeilInclusion := .of_continuous_injective_isClosedMap
    τ.globalWeilInclusion.continuous τ.globalWeilInclusion_injective
    τ.isProperMap_globalWeilInclusion.isClosedMap
  -- The embedding of `E` in `Kˢ` that corresponds under `τ` to the inclusion `E ⊆ Eˢ`.
  obtain ⟨σ, h⟩ := τ.exists_comp_eq_of_isSepClosed_of_isSeparable
    (IsScalarTower.toAlgHom K E (SeparableClosure E))
  have hσ (x : E) : τ (σ x) = algebraMap E _ x := DFunLike.congr_fun h x
  have : FiniteDimensional K σ.fieldRange := σ.equivFieldRange.toLinearEquiv.finiteDimensional
  have ho := σ.fieldRange.isOpen_globalWeilSubgroup
  rw [← range_globalWeilInclusion_eq_globalWeilSubgroup hσ] at ho
  exact ⟨hc.isEmbedding, ho⟩

variable (τ) in
/-- **The universal property of `W_E → W_K`**: a continuous homomorphism to `W_K` whose values lie
over the image of `Gal(Eˢ/E)` in `Gal(Kˢ/K)` factors uniquely through `W_E`. -/
theorem _root_.AlgHom.existsUnique_globalWeilInclusion_comp_eq {X : Type*} [Monoid X]
    [TopologicalSpace X] (f : X →ₜ* GlobalWeilGroup K)
    (hf : ∀ x, globalWeilToAbsolute K (f x) ∈
      (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup E →* AbsoluteGaloisGroup K).range) :
    ∃! g : X →ₜ* GlobalWeilGroup E, τ.globalWeilInclusion.comp g = f := by
  obtain ⟨g, hg, -⟩ := ((f : X →* GlobalWeilGroup K).existsUnique_comp_eq_iff_of_injective
    (τ.globalWeilInclusion : GlobalWeilGroup E →* GlobalWeilGroup K)
    τ.globalWeilInclusion_injective).2 fun x ↦
      MonoidHom.mem_range.1 (τ.range_globalWeilInclusion.ge (hf x))
  replace hg (x) : τ.globalWeilInclusion (g x) = f x := DFunLike.congr_fun hg x
  refine ⟨⟨g, ?_⟩, ContinuousMonoidHom.ext hg, fun g' hg' ↦ ContinuousMonoidHom.ext fun x ↦
    τ.globalWeilInclusion_injective ((DFunLike.congr_fun hg' x).trans (hg x).symm)⟩
  exact τ.isOpenEmbedding_globalWeilInclusion.isInducing.continuous_iff.2
    ((map_continuous f).congr fun x ↦ (hg x).symm)

/-! ### Idele classes and the norm -/

section IdeleClass

variable (τ)

/-- **Restriction to a finite extension is the norm on idele classes.** The homomorphisms
`W_E → C_E` and `W_K → C_K` are related by the norm `C_E → C_K`. -/
@[simp]
theorem _root_.AlgHom.globalWeilToIdeleClass_globalWeilInclusion (w : GlobalWeilGroup E) :
    globalWeilToIdeleClass K (τ.globalWeilInclusion w) =
      ideleClassNormMap K E (globalWeilToIdeleClass E w) := by
  obtain ⟨N, ι, -, _, hι, -⟩ := τ.exists_finiteGaloisIntermediateField_comp_eq_val ⊥
  rw [← ι.relativeGlobalWeilToIdeleClass_globalWeilToRelative,
    ← N.toIntermediateField.val.relativeGlobalWeilToIdeleClass_globalWeilToRelative,
    ← relativeGlobalWeilToIdeleClass_relativeGlobalWeilInclusion]
  exact (isKerConj_globalWeilToRelative_globalWeilInclusion
    (κ := N.toIntermediateField.val) hι).map_eq (M := IdeleClassGroup (𝓞 K) K)
      (relativeGlobalWeilToIdeleClass K N : RelativeGlobalWeilGroup K N →* _) w

section Galois

variable {τ} [IsGalois K E] {σ : E →ₐ[K] SeparableClosure K}

/-- For `E/K` Galois, the homomorphism `W_E → W_K → W_{E/K}` is `W_E → C_E` followed by the
inclusion of `C_E`. -/
theorem globalWeilToRelative_globalWeilInclusion (hσ : ∀ x, τ (σ x) = algebraMap E _ x)
    (w : GlobalWeilGroup E) :
    σ.globalWeilToRelative (τ.globalWeilInclusion w) =
      (relativeGlobalWeilExtension K E).inl (globalWeilToIdeleClass E w) := by
  let κ := Algebra.ofId E (SeparableClosure E)
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 <|
    isKerConj_globalWeilToRelative_globalWeilInclusion (κ := κ) hσ
  -- The group `W_{E/E}` is `C_E`, because `Gal(E/E)` is trivial.
  obtain ⟨d, hd⟩ := (relativeGlobalWeilExtension E E).rightHom_eq_one_iff.1
    (Subsingleton.elim ((relativeGlobalWeilExtension E E).rightHom (κ.globalWeilToRelative w)) 1)
  have hN : ideleClassNormMap E E d = d := by
    simpa [ideleClassExtension_self] using ideleClassNormMap_ideleClassExtension (K := E) (L := E) d
  rw [hc, ← hd, relativeGlobalWeilInclusion_inl,
    κ.globalWeilToIdeleClass_eq_ideleClassNormMap hd.symm, hN, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (mul_inv_cancel_comm c d)

/-- **For `E/K` Galois, the two homomorphisms to `C_E` agree**: on the image of `w ∈ W_E` in `W_K`,
the homomorphism `σ.globalWeilToIdeleClass` from the subgroup attached to `E` takes the value of
`W_E → C_E` at `w`. -/
theorem globalWeilToIdeleClass_mk_globalWeilInclusion (hσ : ∀ x, τ (σ x) = algebraMap E _ x)
    (w : GlobalWeilGroup E) :
    σ.globalWeilToIdeleClass ⟨τ.globalWeilInclusion w,
      (range_globalWeilInclusion_eq_globalWeilSubgroup hσ).le ⟨w, rfl⟩⟩ =
      globalWeilToIdeleClass E w :=
  σ.globalWeilToIdeleClass_eq_iff.2 (globalWeilToRelative_globalWeilInclusion hσ w)

end Galois

/-- **Restriction to a finite extension is composition with the norm.** The homomorphism of `W_K`
attached to `χ : C_K → A` restricts on `W_E` to the one attached to `χ ∘ N_{E/K} : C_E → A`. -/
@[simp]
theorem _root_.AlgHom.globalWeilHomEquiv_comp_globalWeilInclusion {A : Type*} [CommMonoid A]
    [TopologicalSpace A] [ContinuousMul A] [T1Space A] (χ : IdeleClassGroup (𝓞 K) K →ₜ* A) :
    (globalWeilHomEquiv K A χ).comp τ.globalWeilInclusion =
      globalWeilHomEquiv E A (χ.comp (ideleClassNormMap K E)) :=
  ContinuousMonoidHom.ext fun w ↦ by simp

/-- **Restriction to a finite extension is base change of Hecke characters**: the quasicharacter of
`W_K` attached to a Hecke character `χ` of `K` restricts on `W_E` to the quasicharacter attached to
the base change of `χ` to `E`. -/
theorem _root_.AlgHom.globalWeilHomEquiv_globalWeilInclusion_eq_baseChange (χ : HeckeCharacter K)
    (w : GlobalWeilGroup E) :
    globalWeilHomEquiv K ℂˣ χ (τ.globalWeilInclusion w) =
      globalWeilHomEquiv E ℂˣ (HeckeCharacter.baseChange E χ) w := by
  simp

/-- **The homomorphism `W_E → W_K` preserves the norm.** -/
@[simp]
theorem _root_.AlgHom.globalWeilAbsNorm_globalWeilInclusion (w : GlobalWeilGroup E) :
    globalWeilAbsNorm K (τ.globalWeilInclusion w) = globalWeilAbsNorm E w := by
  obtain ⟨N, ι, -, _, hι, -⟩ := τ.exists_finiteGaloisIntermediateField_comp_eq_val ⊥
  rw [← ι.relativeGlobalWeilAbsNorm_globalWeilToRelative,
    ← N.toIntermediateField.val.relativeGlobalWeilAbsNorm_globalWeilToRelative,
    ← relativeGlobalWeilAbsNorm_relativeGlobalWeilInclusion (K := K) (E := E)]
  exact (isKerConj_globalWeilToRelative_globalWeilInclusion
    (κ := N.toIntermediateField.val) hι).map_eq (relativeGlobalWeilAbsNorm K N) w

/-- **The homomorphism `W_E → W_K` preserves the norm quasicharacters.** -/
@[simp]
theorem _root_.AlgHom.globalWeilNormPow_globalWeilInclusion (s : ℂ) (w : GlobalWeilGroup E) :
    globalWeilNormPow K s (τ.globalWeilInclusion w) = globalWeilNormPow E s w :=
  Units.ext <| by simp

end IdeleClass

/-! ### Towers and change of the embedding -/

variable (K) in
/-- For the identity of `Kˢ`, the homomorphism `W_K → W_K` is the conjugation by an element with
trivial image in the absolute Galois group. -/
theorem exists_globalWeilInclusion_id_eq_conj :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ w, (AlgHom.id K (SeparableClosure K)).globalWeilInclusion w = z * w * z⁻¹ :=
  exists_eq_conj_of_forall_isKerConj_globalWeilToRelative (φ := id) fun F ↦
      (isKerConj_globalWeilToRelative_globalWeilInclusion (ι := F.toIntermediateField.val)
        (κ := F.toIntermediateField.val) fun _ ↦ rfl).trans <|
          (isKerConj_relativeGlobalWeilInclusion_self K F).comp
            F.toIntermediateField.val.globalWeilToRelative

variable (τ) in
/-- **The homomorphisms `W_F → W_E → W_K` are compatible in towers** `K ⊆ E ⊆ F`, up to conjugation
by an element of `W_K` with trivial image in the absolute Galois group. -/
theorem _root_.AlgHom.exists_globalWeilInclusion_comp_eq_conj {F : Type} [Field F]
    [NumberField F] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    (τ' : SeparableClosure E →ₐ[E] SeparableClosure F) :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ w, τ.globalWeilInclusion (τ'.globalWeilInclusion w) =
        z * (compSeparableClosure τ τ').globalWeilInclusion w * z⁻¹ := by
  refine (compSeparableClosure τ τ').exists_eq_conj_globalWeilInclusion_of_forall_isKerConj
    fun N _ ι hι ↦ ?_
  have : IsScalarTower K E N := .of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K E (SeparableClosure F) x)
  have : IsGalois E N := .tower_top_of_isGalois K E N
  let μ := N.toIntermediateField.val
  have hι' (x : N) : τ' (τ (ι x)) = μ x := (compSeparableClosure_apply τ τ' _).symm.trans (hι x)
  -- The embedding `κ : N → Eˢ` between `ι : N → Kˢ` and `N ⊆ Fˢ`.
  let κ : N →ₐ[E] SeparableClosure E :=
    { toRingHom := (τ : SeparableClosure K →+* SeparableClosure E).comp ι
      commutes' x := τ'.injective <| (hι' _).trans (τ'.commutes x).symm }
  exact ((isKerConj_globalWeilToRelative_globalWeilInclusion (ι := ι) (κ := κ) fun _ ↦ rfl).comp
      τ'.globalWeilInclusion).trans <|
    (isKerConj_globalWeilToRelative_globalWeilInclusion (K := E) (ι := κ) (κ := μ)
      hι').relativeGlobalWeilInclusion.trans <|
      (isKerConj_relativeGlobalWeilInclusion_comp K E N F).comp μ.globalWeilToRelative

variable (τ) in
/-- **A change of the embedding is a conjugation.** For two embeddings `τ` and `τ'` of `Kˢ` in `Eˢ`
over `K`, the homomorphism `τ'.globalWeilInclusion` is the conjugate of `τ.globalWeilInclusion` by
an element `z` of `W_K` whose image `σ` in the absolute Galois group satisfies `τ' ∘ σ = τ`. -/
theorem _root_.AlgHom.exists_globalWeilInclusion_eq_conj
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure E) :
    ∃ z : GlobalWeilGroup K, (∀ x, τ' (globalWeilToAbsolute K z x) = τ x) ∧
      ∀ w, τ'.globalWeilInclusion w = z * τ.globalWeilInclusion w * z⁻¹ := by
  obtain ⟨σ, hσ⟩ := τ'.exists_comp_eq_of_normal τ
  obtain ⟨z, rfl⟩ := globalWeilToAbsolute_surjective K σ
  have hz (x) : τ' (globalWeilToAbsolute K z x) = τ x := DFunLike.congr_fun hσ x
  obtain ⟨y, hy, h⟩ := τ'.exists_eq_conj_globalWeilInclusion_of_forall_isKerConj
    (φ := fun w ↦ z * τ.globalWeilInclusion w * z⁻¹) fun N _ ι hι ↦ by
      let κ := N.toIntermediateField.val
      let s := ι.restrictNormalHom (globalWeilToAbsolute K z)⁻¹
      -- The embeddings `ι ∘ s` and `κ` correspond to each other under `τ`.
      have hs (x : N) : τ (ι.comp (s : N →ₐ[K] N) x) = κ x := by
        refine .trans (congrArg τ (ι.restrictNormalHom_commutes _ x)) ?_
        rw [← hz, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
        exact hι x
      have h := (ι.isKerConj_globalWeilToRelative_comp (e := (ι.globalWeilToRelative z)⁻¹) (s := s)
        (by rw [map_inv, AlgHom.rightHom_globalWeilToRelative, ← map_inv])).comp
          τ.globalWeilInclusion
      simp only [inv_inv, ← map_mul, ← map_inv] at h
      exact h.symm.trans (isKerConj_globalWeilToRelative_globalWeilInclusion hs)
  refine ⟨y⁻¹ * z, by simpa [hy] using hz, fun w ↦ ?_⟩
  have hw : z * τ.globalWeilInclusion w * z⁻¹ = y * τ'.globalWeilInclusion w * y⁻¹ := h w
  calc τ'.globalWeilInclusion w = y⁻¹ * (y * τ'.globalWeilInclusion w * y⁻¹) * y := by group
    _ = y⁻¹ * z * τ.globalWeilInclusion w * (y⁻¹ * z)⁻¹ := by rw [← hw]; group

end Construction

end TauCeti.ClassFieldTheory
