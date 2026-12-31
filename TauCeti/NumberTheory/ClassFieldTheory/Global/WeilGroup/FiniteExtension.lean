/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IntermediateField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Quasicharacter
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Normal.Closure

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

* `TauCeti.ClassFieldTheory.globalWeilInclusion τ`: the homomorphism `W_E → W_K` for an embedding
  `τ : Kˢ → Eˢ` over `K`.

## Main results

In the namespace `TauCeti.ClassFieldTheory`:

* `kerConj_globalWeilToRelative_globalWeilInclusion`: it induces the inclusions
  `W_{L/E} → W_{L/K}`, up to conjugation by `C_L`.
* `exists_eq_conj_globalWeilInclusion`: this property determines it up to conjugation.
* `globalWeilToAbsolute_globalWeilInclusion`: it lies over the map of absolute Galois groups.
* `isOpenEmbedding_globalWeilInclusion`, `range_globalWeilInclusion`,
  `index_range_globalWeilInclusion`: it is an open embedding onto the inverse image of
  `Gal(Eˢ/E)`, which has index `[E:K]`.
* `existsUnique_globalWeilInclusion_comp_eq`: a continuous homomorphism to `W_K` with values over
  `Gal(Eˢ/E)` factors uniquely through it.
* `relativeGlobalWeilToIdeleClass_globalWeilInclusion`,
  `relativeGlobalWeilHomEquiv_globalWeilInclusion`,
  `relativeGlobalWeilHomEquiv_globalWeilInclusion_eq_baseChange`: compatibility with the norm of
  idele classes, and with the base change of Hecke characters.
* `exists_globalWeilInclusion_id_eq_conj`, `exists_globalWeilInclusion_comp_eq_conj`: for `τ = id`,
  so that `E = K`, it is the conjugation by an element with trivial image in the absolute Galois
  group, and it is compatible in towers up to such a conjugation.
* `exists_globalWeilInclusion_eq_conj`: a change of `τ` by an element of `W_K` is a conjugation.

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
private theorem kerConj_transition (κ : M →ₐ[E] SeparableClosure E) (j : L →ₐ[E] M) :
    (relativeGlobalWeilExtension K L).KerConj
      (fun w ↦ (j.restrictScalars K).relativeGlobalWeilTransition
        (relativeGlobalWeilInclusion K E M (κ.globalWeilToRelative w)))
      fun w ↦ relativeGlobalWeilInclusion K E L ((κ.comp j).globalWeilToRelative w) := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower E L M := .of_algHom j
  have : IsScalarTower K L M := .of_algHom (j.restrictScalars K)
  have hK : IsScalarTower.toAlgHom K L M = j.restrictScalars K := AlgHom.ext fun _ ↦ rfl
  have hE : IsScalarTower.toAlgHom E L M = j := AlgHom.ext fun _ ↦ rfl
  have h₁ := kerConj_relativeGlobalWeilTransition_relativeGlobalWeilInclusion K E L M
  have h₂ := κ.kerConj_relativeGlobalWeilTransition_globalWeilToRelative j
  rw [← AlgHom.relativeGlobalWeilTransition_toAlgHom, hK,
    ← AlgHom.relativeGlobalWeilTransition_toAlgHom, hE] at h₁
  exact (h₁.comp κ.globalWeilToRelative).trans h₂.relativeGlobalWeilInclusion

variable {ι : L →ₐ[K] SeparableClosure K} {κ : L →ₐ[E] SeparableClosure E}
  {ι' : M →ₐ[K] SeparableClosure K} {κ' : M →ₐ[E] SeparableClosure E}

variable {τ} in
/-- The homomorphism `W_E → W_{L/E} → W_{L/K} → W_{F/K}` does not depend on the choice of `L`, up to
conjugation. -/
private theorem kerConj_of_comp_eq {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (hκ : ∀ x, τ (ι x) = κ x) (hκ' : ∀ x, τ (ι' x) = κ' x) {k : F →ₐ[K] L} {k' : F →ₐ[K] M}
    (h : ι.comp k = ι'.comp k') :
    (relativeGlobalWeilExtension K F).KerConj
      (fun w ↦ k.relativeGlobalWeilTransition
        (relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w)))
      fun w ↦ k'.relativeGlobalWeilTransition
        (relativeGlobalWeilInclusion K E M (κ'.globalWeilToRelative w)) := by
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K ι'.fieldRange := ι'.equivFieldRange.toLinearEquiv.finiteDimensional
  -- Both are the homomorphism through a common larger field `N`.
  obtain ⟨N, ν, _, hν, hN⟩ :=
    τ.exists_finiteGaloisIntermediateField_ge (ι.fieldRange ⊔ ι'.fieldRange)
  let θ (w : GlobalWeilGroup E) :=
    relativeGlobalWeilInclusion K E N (N.toIntermediateField.val.globalWeilToRelative w)
  have key {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
      [IsGalois K L] [IsGalois E L] {ι : L →ₐ[K] SeparableClosure K}
      {κ : L →ₐ[E] SeparableClosure E}
      (hκ : ∀ x, τ (ι x) = κ x) (hι : ι.fieldRange ≤ ν.fieldRange) (k : F →ₐ[K] L) :
      ∃ i : F →ₐ[K] N, ν.comp i = ι.comp k ∧ (relativeGlobalWeilExtension K F).KerConj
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
    · exact ((kerConj_transition (K := K) N.toIntermediateField.val j).relativeGlobalWeilTransition
        k).symm.trans <|
          (k.kerConj_relativeGlobalWeilTransition_comp (j.restrictScalars K)).comp θ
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
        (relativeGlobalWeilExtension K L).KerConj (fun w ↦ ι.globalWeilToRelative (φ w))
          fun w ↦ relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w) := by
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  choose N ν _ hν hN using fun F : FiniteGaloisIntermediateField K (SeparableClosure K) ↦
    τ.exists_finiteGaloisIntermediateField_ge F.toIntermediateField
  have hF (F : FiniteGaloisIntermediateField K (SeparableClosure K)) :
      ∃ k : F →ₐ[K] N F, (ν F).comp k = F.toIntermediateField.val :=
    (AlgHom.range_comp_left_of_injective (ν F) (ν F).injective).ge fun x ↦ hN F x.property
  choose k hk using hF
  obtain ⟨φ, hφ⟩ := exists_forall_kerConj_globalWeilToRelative
    (fun F ↦ (k F).relativeGlobalWeilTransition.comp
      ((relativeGlobalWeilInclusion K E (N F)).comp
        (N F).toIntermediateField.val.globalWeilToRelative))
    fun F F' h ↦
      (((IntermediateField.inclusion h).kerConj_relativeGlobalWeilTransition_comp (k F')).comp
        fun w ↦ relativeGlobalWeilInclusion K E (N F')
          ((N F').toIntermediateField.val.globalWeilToRelative w)).trans <|
        kerConj_of_comp_eq (hν F') (hν F) <| AlgHom.ext fun x ↦
          (DFunLike.congr_fun (hk F') _).trans (DFunLike.congr_fun (hk F) x).symm
  refine ⟨φ, fun L _ _ _ _ _ _ _ ι κ' hκ' ↦ ?_⟩
  -- Compare with the image `F` of `ι`, for which this holds by construction.
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois K ι.fieldRange := .of_algEquiv ι.equivFieldRange
  obtain ⟨F, hF⟩ : ∃ F : FiniteGaloisIntermediateField K (SeparableClosure K),
      F.toIntermediateField = ι.fieldRange := ⟨{ ι.fieldRange with }, rfl⟩
  let i : L →ₐ[K] F := (IntermediateField.inclusion hF.ge).comp ι.equivFieldRange.toAlgHom
  have h₁ :=
    F.toIntermediateField.val.kerConj_relativeGlobalWeilTransition_globalWeilToRelative i
  have h₂ := (hφ F).relativeGlobalWeilTransition i
  have h₃ := (i.kerConj_relativeGlobalWeilTransition_comp (k F)).comp fun w ↦
      relativeGlobalWeilInclusion K E (N F) ((N F).toIntermediateField.val.globalWeilToRelative w)
  have h₄ := kerConj_of_comp_eq (κ := (N F).toIntermediateField.val) (k := (k F).comp i)
    (k' := AlgHom.id K L) (hν F) hκ' <| AlgHom.ext fun x ↦ DFunLike.congr_fun (hk F) (i x)
  have h₅ := (AlgHom.kerConj_relativeGlobalWeilTransition_id K L).comp fun w ↦
      relativeGlobalWeilInclusion K E L (κ'.globalWeilToRelative w)
  exact (h₁.symm.comp φ).trans (h₂.trans (h₃.trans (h₄.trans h₅)))

/-- **The homomorphism `W_E → W_K`** from the global Weil group of a finite extension `E` of `K`,
for an embedding `τ : Kˢ → Eˢ` over `K`. It is a continuous homomorphism that induces the inclusions
`W_{L/E} → W_{L/K}` up to conjugation
(`kerConj_globalWeilToRelative_globalWeilInclusion`). It is a choice, unique up to
conjugation by an element of `W_K` with trivial image in the absolute Galois group
(`exists_eq_conj_globalWeilInclusion`). -/
def globalWeilInclusion : GlobalWeilGroup E →ₜ* GlobalWeilGroup K :=
  (exists_globalWeilInclusion τ).choose

variable {τ}

/-- **The homomorphism `W_E → W_K` induces the inclusions `W_{L/E} → W_{L/K}`**, up to conjugation
by an element of `C_L`. Here `L ⊇ E` is a finite Galois extension of `K`, with embeddings
`ι : L → Kˢ` and `κ : L → Eˢ` that correspond to each other under `τ`. -/
theorem kerConj_globalWeilToRelative_globalWeilInclusion (hκ : ∀ x, τ (ι x) = κ x) :
    (relativeGlobalWeilExtension K L).KerConj
      (fun w ↦ ι.globalWeilToRelative (globalWeilInclusion τ w))
      fun w ↦ relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w) :=
  (exists_globalWeilInclusion τ).choose_spec L ι κ hκ

variable (ι κ) in
/-- On homomorphisms from `W_{L/K}` to a commutative monoid, the homomorphism `W_E → W_K` induces
the restriction along `W_{L/E} → W_{L/K}`. Here the embeddings of `L` in `Kˢ` and `Eˢ` are
arbitrary. -/
theorem map_globalWeilToRelative_globalWeilInclusion {A : Type*} [CommMonoid A]
    (f : RelativeGlobalWeilGroup K L →* A) (w : GlobalWeilGroup E) :
    f (ι.globalWeilToRelative (globalWeilInclusion τ w)) =
      f (relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w)) := by
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  -- The embedding that corresponds to `κ` under `τ`.
  obtain ⟨ι₀, hι₀⟩ := (AlgHom.range_comp_left_of_injective τ τ.injective).ge fun x ↦
    τ.bijective_separableClosure.surjective (κ.restrictScalars K x)
  exact (ι.map_globalWeilToRelative_eq ι₀ f _).trans <|
    (kerConj_globalWeilToRelative_globalWeilInclusion fun x ↦ DFunLike.congr_fun hι₀ x).map_eq f w

variable (τ) in
/-- **Uniqueness of the homomorphism `W_E → W_K`.** A map `φ : W_E → W_K` that induces the
inclusions `W_{N/E} → W_{N/K}` up to conjugation by the `C_N`, for the finite Galois extensions `N`
of `E` in `Eˢ` that are Galois over `K`, is the conjugate of `globalWeilInclusion τ` by an element
of `W_K` with trivial image in the absolute Galois group. -/
theorem exists_eq_conj_globalWeilInclusion {φ : GlobalWeilGroup E → GlobalWeilGroup K}
    (hφ : ∀ (N : FiniteGaloisIntermediateField E (SeparableClosure E)) [IsGalois K N]
      (ι : N →ₐ[K] SeparableClosure K), (∀ x, τ (ι x) = x) →
        (relativeGlobalWeilExtension K N).KerConj (fun w ↦ ι.globalWeilToRelative (φ w)) fun w ↦
          relativeGlobalWeilInclusion K E N
            (N.toIntermediateField.val.globalWeilToRelative w)) :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ w, φ w = z * globalWeilInclusion τ w * z⁻¹ := by
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  refine exists_eq_conj_of_forall_kerConj_globalWeilToRelative fun F ↦ ?_
  obtain ⟨N, ν, _, hν, hFN⟩ := τ.exists_finiteGaloisIntermediateField_ge F.toIntermediateField
  obtain ⟨k, hk⟩ : ∃ k : F →ₐ[K] N, ν.comp k = F.toIntermediateField.val :=
    (AlgHom.range_comp_left_of_injective ν ν.injective).ge fun x ↦ hFN x.property
  have h := (hφ N ν hν).trans
    (kerConj_globalWeilToRelative_globalWeilInclusion (κ := N.toIntermediateField.val) hν).symm
  -- The maps to `W_{F/K}` factor through `W_{N/K}`, up to conjugation.
  have hF := ν.kerConj_relativeGlobalWeilTransition_globalWeilToRelative k
  rw [hk] at hF
  exact (hF.symm.comp φ).trans <|
    (h.relativeGlobalWeilTransition k).trans (hF.comp (globalWeilInclusion τ))

/-! ### The map of absolute Galois groups -/

private theorem rightHom_globalWeilToRelative_globalWeilInclusion (hκ : ∀ x, τ (ι x) = κ x)
    (w : GlobalWeilGroup E) :
    (relativeGlobalWeilExtension K L).rightHom (ι.globalWeilToRelative (globalWeilInclusion τ w)) =
      AlgEquiv.restrictScalarsHom K (κ.restrictNormalHom (globalWeilToAbsolute E w)) := by
  rw [(kerConj_globalWeilToRelative_globalWeilInclusion hκ).rightHom_eq,
    rightHom_relativeGlobalWeilInclusion, AlgHom.rightHom_globalWeilToRelative,
    AlgEquiv.restrictScalarsHom_apply]

variable (τ) in
/-- **The homomorphism `W_E → W_K` lies over the map of absolute Galois groups**
`Gal(Eˢ/E) → Gal(Kˢ/K)` along `τ`. -/
@[simp]
theorem globalWeilToAbsolute_globalWeilInclusion (w : GlobalWeilGroup E) :
    globalWeilToAbsolute K (globalWeilInclusion τ w) =
      absoluteGaloisGroupMap τ (globalWeilToAbsolute E w) := by
  refine inv_mul_eq_one.1 (TauCeti.eq_one_of_forall_restrictNormalHom_eq_one fun F ↦ ?_)
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  obtain ⟨N, ν, _, hν, hFN⟩ := τ.exists_finiteGaloisIntermediateField_ge F.toIntermediateField
  obtain ⟨k, hk⟩ : ∃ k : F →ₐ[K] N, ν.comp k = F.toIntermediateField.val :=
    (AlgHom.range_comp_left_of_injective ν ν.injective).ge fun x ↦ hFN x.property
  replace hν (x : N) : τ (ν x) = N.toIntermediateField.val x := by
    rw [hν, IntermediateField.coe_val]
  rw [← IntermediateField.restrictNormalHom_val, ← hk, ← AlgHom.restrictNormalHom_restrictNormalHom,
    map_mul, map_inv, ← AlgHom.rightHom_globalWeilToRelative,
    rightHom_globalWeilToRelative_globalWeilInclusion hν,
    AlgHom.restrictNormalHom_absoluteGaloisGroupMap _ hν, inv_mul_cancel, map_one]

/-! ### The topology and the image -/

variable (τ) in
/-- The homomorphism `W_E → W_K` is a proper map. -/
theorem isProperMap_globalWeilInclusion : IsProperMap (globalWeilInclusion τ) := by
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  obtain ⟨N, ι, _, hι, -⟩ := τ.exists_finiteGaloisIntermediateField_ge ⊥
  let κ := N.toIntermediateField.val
  obtain ⟨c, hc⟩ := GroupExtension.kerConj_iff.1 <|
    kerConj_globalWeilToRelative_globalWeilInclusion (κ := κ) hι
  have ho := isOpenEmbedding_relativeGlobalWeilInclusion K E N
  -- The image of `W_{N/E}` in `W_{N/K}` is closed, because it is an open subgroup.
  have hcl : IsClosedEmbedding (relativeGlobalWeilInclusion K E N) :=
    ⟨ho.isEmbedding, Subgroup.isClosed_of_isOpen (relativeGlobalWeilInclusion K E N :
      RelativeGlobalWeilGroup E N →* RelativeGlobalWeilGroup K N).range ho.isOpen_range⟩
  refine isProperMap_of_comp_of_t2 (map_continuous (globalWeilInclusion τ))
    (map_continuous ι.globalWeilToRelative) ?_
  rw [show ι.globalWeilToRelative ∘ globalWeilInclusion τ = _ from funext hc]
  exact ((Homeomorph.mulRight _).isProperMap.comp (Homeomorph.mulLeft _).isProperMap).comp
    (hcl.isProperMap.comp κ.isProperMap_globalWeilToRelative)

variable (τ) in
/-- The homomorphism `W_E → W_K` is injective. -/
theorem globalWeilInclusion_injective : Function.Injective (globalWeilInclusion τ) := by
  refine (injective_iff_map_eq_one _).2 fun w hw ↦
    eq_one_of_forall_globalWeilToRelative_eq_one E fun F ↦ ?_
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have : FiniteDimensional K (F.toIntermediateField.restrictScalars K) :=
    Module.Finite.trans (R := K) E F
  have : Algebra.IsAlgebraic K (SeparableClosure E) := .trans K E _
  -- `F` lies in a finite Galois extension `N` of `E` that is Galois over `K`.
  obtain ⟨N, _, hFN⟩ :=
    (F.toIntermediateField.restrictScalars K).exists_finiteGaloisIntermediateField_isGalois_ge E
  replace hFN := (IntermediateField.restrictScalars_le_iff K).1 hFN
  let κ := N.toIntermediateField.val
  obtain ⟨ι, hι⟩ := (AlgHom.range_comp_left_of_injective τ τ.injective).ge fun x ↦
    τ.bijective_separableClosure.surjective (κ.restrictScalars K x)
  have hN : κ.globalWeilToRelative w = 1 :=
    (map_eq_one_iff _ (relativeGlobalWeilInclusion_injective K E N)).1 <|
      ((kerConj_globalWeilToRelative_globalWeilInclusion fun x ↦
        DFunLike.congr_fun hι x).eq_one_iff w).1 <| by rw [hw, map_one]
  exact ((κ.kerConj_relativeGlobalWeilTransition_globalWeilToRelative
    (IntermediateField.inclusion hFN)).eq_one_iff w).1 (by rw [hN, map_one])

/-- The image of `x ∈ W_K` in `W_{L/K}` lies in `W_{L/E}` exactly when the image of `x` in the
absolute Galois group fixes `τ⁻¹(E)`. -/
private theorem globalWeilToRelative_mem_range_iff
    (hι : ∀ x : E, τ (ι (algebraMap E L x)) = algebraMap E _ x) {x : GlobalWeilGroup K} :
    ι.globalWeilToRelative x ∈ (relativeGlobalWeilInclusion K E L :
        RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).range ↔
      ∀ (y : E) (z : SeparableClosure K), τ z = algebraMap E _ y →
        globalWeilToAbsolute K x z = z := by
  rw [range_relativeGlobalWeilInclusion, Subgroup.mem_comap,
    range_restrictScalarsHom_eq_embeddingSubgroup, mem_embeddingSubgroup_iff]
  refine forall_congr' fun y ↦ ?_
  have h : ι ((relativeGlobalWeilExtension K L).rightHom (ι.globalWeilToRelative x)
      (algebraMap E L y)) = globalWeilToAbsolute K x (ι (algebraMap E L y)) := by
    rw [AlgHom.rightHom_globalWeilToRelative, ι.restrictNormalHom_commutes]
  refine ⟨fun hy z hz ↦ ?_, fun hy ↦ ι.injective (h.trans (hy _ (hι y)))⟩
  obtain rfl : z = ι (algebraMap E L y) := τ.injective (hz.trans (hι y).symm)
  exact h.symm.trans (congrArg ι hy)

/-- **The image of `W_E` in `W_K` is determined at a finite level.** For a finite Galois extension
`L ⊇ E` of `K`, with an embedding `ι : L → Kˢ` such that `τ ∘ ι` is the identity on `E`, an element
of `W_K` lies in the image of `W_E` exactly when its image in `W_{L/K}` lies in the image of
`W_{L/E}`. -/
theorem range_globalWeilInclusion_eq_comap
    (hι : ∀ x : E, τ (ι (algebraMap E L x)) = algebraMap E _ x) :
    (globalWeilInclusion τ : GlobalWeilGroup E →* GlobalWeilGroup K).range =
      (relativeGlobalWeilInclusion K E L :
        RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).range.comap
          (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L) := by
  let κ : L →ₐ[E] SeparableClosure E :=
    { toRingHom := (τ : SeparableClosure K →+* SeparableClosure E).comp ι
      commutes' := hι }
  have hκ (x : L) : τ (ι x) = κ x := rfl
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨w, rfl⟩
    rw [Subgroup.mem_comap, range_relativeGlobalWeilInclusion, Subgroup.mem_comap]
    exact ⟨_, (rightHom_globalWeilToRelative_globalWeilInclusion hκ w).symm⟩
  -- The image is closed, so it is enough to approximate `x` by elements of the image.
  have hcl : IsClosed (Set.range (globalWeilInclusion τ)) :=
    (isProperMap_globalWeilInclusion τ).isClosedMap.isClosed_range
  refine hcl.closure_eq.le (mem_closure_iff_nhds_one.2 fun U hU ↦ ?_)
  obtain ⟨F, hF⟩ := exists_ker_globalWeilToRelative_subset K hU
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  obtain ⟨N, ν, _, hν, hN⟩ := τ.exists_finiteGaloisIntermediateField_ge F.toIntermediateField
  let μ := N.toIntermediateField.val
  obtain ⟨c, hc⟩ := GroupExtension.kerConj_iff.1 <|
    kerConj_globalWeilToRelative_globalWeilInclusion (κ := μ) hν
  let C := (relativeGlobalWeilExtension K N).inl c
  have hC : C ∈ (relativeGlobalWeilInclusion K E N :
      RelativeGlobalWeilGroup E N →* RelativeGlobalWeilGroup K N).range :=
    ⟨_, relativeGlobalWeilInclusion_inl K E N c⟩
  -- The image of `x` in `W_{N/K}` lies in `W_{N/E}`, because its image in `W_{L/K}` lies in
  -- `W_{L/E}`.
  have hx' := (globalWeilToRelative_mem_range_iff fun y ↦ hν (algebraMap E N y)).2
    ((globalWeilToRelative_mem_range_iff hι).1 hx)
  obtain ⟨y, hy⟩ := mul_mem (mul_mem (inv_mem hC) hx') hC
  obtain ⟨w, rfl⟩ := μ.isOpenQuotientMap_globalWeilToRelative.surjective y
  have hw : ν.globalWeilToRelative (globalWeilInclusion τ w / x) = 1 := by
    rw [map_div, hc, div_eq_one]
    -- `hy` reads the inclusion as a homomorphism of groups.
    rw [show relativeGlobalWeilInclusion K E N (μ.globalWeilToRelative w) = _ from hy]
    simp only [C]
    group
  refine ⟨_, ⟨w, rfl⟩, hF ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : F →ₐ[K] N, ν.comp k = F.toIntermediateField.val :=
    (AlgHom.range_comp_left_of_injective ν ν.injective).ge fun x ↦ hN x.property
  exact hk ▸ ((ν.kerConj_relativeGlobalWeilTransition_globalWeilToRelative k).eq_one_iff _).1
    (by rw [hw, map_one])

variable (τ) in
/-- **The image of `W_E` in `W_K`** is the inverse image of the image of `Gal(Eˢ/E)` in
`Gal(Kˢ/K)`. -/
theorem range_globalWeilInclusion :
    (globalWeilInclusion τ : GlobalWeilGroup E →* GlobalWeilGroup K).range =
      (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup E →* AbsoluteGaloisGroup K).range.comap
        (globalWeilToAbsolute K : GlobalWeilGroup K →* AbsoluteGaloisGroup K) := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨globalWeilToAbsolute E w, (globalWeilToAbsolute_globalWeilInclusion τ w).symm⟩
  · obtain ⟨g, hg⟩ := hx
    have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
    obtain ⟨N, ι, _, hι, -⟩ := τ.exists_finiteGaloisIntermediateField_ge ⊥
    let κ := N.toIntermediateField.val
    rw [range_globalWeilInclusion_eq_comap fun x ↦ (hι _).trans (κ.commutes x), Subgroup.mem_comap,
      range_relativeGlobalWeilInclusion, Subgroup.mem_comap]
    exact ⟨κ.restrictNormalHom g,
      (ι.restrictNormalHom_absoluteGaloisGroupMap (κ := κ) hι g).symm.trans <|
        (congrArg _ hg).trans (AlgHom.rightHom_globalWeilToRelative _ x).symm⟩

variable (τ) in
/-- The index of `W_E` in `W_K` is `[E:K]`. -/
theorem index_range_globalWeilInclusion :
    (globalWeilInclusion τ : GlobalWeilGroup E →* GlobalWeilGroup K).range.index =
      Module.finrank K E := by
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  obtain ⟨N, ι, _, hι, -⟩ := τ.exists_finiteGaloisIntermediateField_ge ⊥
  rw [range_globalWeilInclusion_eq_comap fun x ↦
      (hι _).trans (N.toIntermediateField.val.commutes x)]
  exact (Subgroup.index_comap_of_surjective _
    ι.isOpenQuotientMap_globalWeilToRelative.surjective).trans
      (index_range_relativeGlobalWeilInclusion K E N)

variable (τ) in
/-- **`W_E` is an open subgroup of `W_K`**, with its own topology. -/
theorem isOpenEmbedding_globalWeilInclusion : IsOpenEmbedding (globalWeilInclusion τ) := by
  have h : IsClosedEmbedding (globalWeilInclusion τ) := .of_continuous_injective_isClosedMap
    (globalWeilInclusion τ).continuous (globalWeilInclusion_injective τ)
    (isProperMap_globalWeilInclusion τ).isClosedMap
  have : (globalWeilInclusion τ : GlobalWeilGroup E →* GlobalWeilGroup K).range.FiniteIndex :=
    ⟨by
      have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
      rw [index_range_globalWeilInclusion]
      exact Module.finrank_pos.ne'⟩
  exact ⟨h.isEmbedding, Subgroup.isOpen_of_isClosed_of_finiteIndex
    (globalWeilInclusion τ : GlobalWeilGroup E →* GlobalWeilGroup K).range h.isClosed_range⟩

variable (τ) in
/-- **The universal property of `W_E → W_K`**: a continuous homomorphism to `W_K` whose values lie
over the image of `Gal(Eˢ/E)` in `Gal(Kˢ/K)` factors uniquely through `W_E`. -/
theorem existsUnique_globalWeilInclusion_comp_eq {X : Type*} [Monoid X] [TopologicalSpace X]
    (f : X →ₜ* GlobalWeilGroup K)
    (hf : ∀ x, globalWeilToAbsolute K (f x) ∈
      (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup E →* AbsoluteGaloisGroup K).range) :
    ∃! g : X →ₜ* GlobalWeilGroup E, (globalWeilInclusion τ).comp g = f := by
  obtain ⟨g, hg, -⟩ := ((f : X →* GlobalWeilGroup K).existsUnique_comp_eq_iff_of_injective
    (globalWeilInclusion τ : GlobalWeilGroup E →* GlobalWeilGroup K)
    (globalWeilInclusion_injective τ)).2 fun x ↦
      MonoidHom.mem_range.1 ((range_globalWeilInclusion τ).ge (hf x))
  replace hg (x) : globalWeilInclusion τ (g x) = f x := DFunLike.congr_fun hg x
  refine ⟨⟨g, ?_⟩, ContinuousMonoidHom.ext hg, fun g' hg' ↦ ContinuousMonoidHom.ext fun x ↦
    globalWeilInclusion_injective τ ((DFunLike.congr_fun hg' x).trans (hg x).symm)⟩
  exact (isOpenEmbedding_globalWeilInclusion τ).isInducing.continuous_iff.2
    ((map_continuous f).congr fun x ↦ (hg x).symm)

/-! ### Idele classes and the norm

The embeddings `ι` and `κ` of `L` in `Kˢ` and `Eˢ` are arbitrary here. -/

section IdeleClass

variable (τ ι κ)

/-- **Restriction to a finite extension is the norm on idele classes.** The homomorphisms
`W_E → W_{L/E} → C_E` and `W_K → W_{L/K} → C_K` are related by the norm `C_E → C_K`. -/
theorem relativeGlobalWeilToIdeleClass_globalWeilInclusion (w : GlobalWeilGroup E) :
    relativeGlobalWeilToIdeleClass K L (ι.globalWeilToRelative (globalWeilInclusion τ w)) =
      ideleClassNormMap K E (relativeGlobalWeilToIdeleClass E L (κ.globalWeilToRelative w)) := by
  rw [← relativeGlobalWeilToIdeleClass_relativeGlobalWeilInclusion]
  exact map_globalWeilToRelative_globalWeilInclusion (A := IdeleClassGroup (𝓞 K) K) ι κ
    (relativeGlobalWeilToIdeleClass K L : RelativeGlobalWeilGroup K L →* _) w

/-- **Restriction to a finite extension is composition with the norm.** The homomorphism of `W_K`
attached to `χ : C_K → A` restricts on `W_E` to the one attached to `χ ∘ N_{E/K} : C_E → A`. -/
theorem relativeGlobalWeilHomEquiv_globalWeilInclusion {A : Type*} [CommMonoid A]
    [TopologicalSpace A] [ContinuousMul A] (χ : IdeleClassGroup (𝓞 K) K →ₜ* A)
    (w : GlobalWeilGroup E) :
    relativeGlobalWeilHomEquiv K L A χ (ι.globalWeilToRelative (globalWeilInclusion τ w)) =
      relativeGlobalWeilHomEquiv E L A (χ.comp (ideleClassNormMap K E))
        (κ.globalWeilToRelative w) :=
  (map_globalWeilToRelative_globalWeilInclusion ι κ
    (relativeGlobalWeilHomEquiv K L A χ : RelativeGlobalWeilGroup K L →* A) w).trans <|
      DFunLike.congr_fun (relativeGlobalWeilHomEquiv_comp_relativeGlobalWeilInclusion E χ) _

/-- **Restriction to a finite extension is base change of Hecke characters**: the quasicharacter of
`W_K` attached to a Hecke character `χ` of `K` restricts on `W_E` to the quasicharacter attached to
the base change of `χ` to `E`. -/
theorem relativeGlobalWeilHomEquiv_globalWeilInclusion_eq_baseChange (χ : HeckeCharacter K)
    (w : GlobalWeilGroup E) :
    relativeGlobalWeilHomEquiv K L ℂˣ χ (ι.globalWeilToRelative (globalWeilInclusion τ w)) =
      relativeGlobalWeilHomEquiv E L ℂˣ (HeckeCharacter.baseChange E χ)
        (κ.globalWeilToRelative w) := by
  rw [relativeGlobalWeilHomEquiv_globalWeilInclusion τ ι κ]
  simp

/-- The homomorphism `W_E → W_K` preserves the norm. -/
theorem relativeGlobalWeilAbsNorm_globalWeilInclusion (w : GlobalWeilGroup E) :
    relativeGlobalWeilAbsNorm K L (ι.globalWeilToRelative (globalWeilInclusion τ w)) =
      relativeGlobalWeilAbsNorm E L (κ.globalWeilToRelative w) :=
  (map_globalWeilToRelative_globalWeilInclusion ι κ _ w).trans
    (relativeGlobalWeilAbsNorm_relativeGlobalWeilInclusion _)

end IdeleClass

/-! ### Towers and change of the embedding -/

variable (K) in
/-- For the identity of `Kˢ`, the homomorphism `W_K → W_K` is the conjugation by an element with
trivial image in the absolute Galois group. -/
theorem exists_globalWeilInclusion_id_eq_conj :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ w, globalWeilInclusion (AlgHom.id K (SeparableClosure K)) w = z * w * z⁻¹ :=
  exists_eq_conj_of_forall_kerConj_globalWeilToRelative (φ := id) fun F ↦
      (kerConj_globalWeilToRelative_globalWeilInclusion (ι := F.toIntermediateField.val)
        (κ := F.toIntermediateField.val) fun _ ↦ rfl).trans <|
          (kerConj_relativeGlobalWeilInclusion_self K F).comp
            F.toIntermediateField.val.globalWeilToRelative

variable (τ) in
/-- **The homomorphisms `W_F → W_E → W_K` are compatible in towers** `K ⊆ E ⊆ F`, up to conjugation
by an element of `W_K` with trivial image in the absolute Galois group. -/
theorem exists_globalWeilInclusion_comp_eq_conj {F : Type} [Field F] [NumberField F] [Algebra K F]
    [Algebra E F] [IsScalarTower K E F] (τ' : SeparableClosure E →ₐ[E] SeparableClosure F) :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ w, globalWeilInclusion τ (globalWeilInclusion τ' w) =
        z * globalWeilInclusion (compSeparableClosure τ τ') w * z⁻¹ := by
  refine exists_eq_conj_globalWeilInclusion (compSeparableClosure τ τ') fun N _ ι hι ↦ ?_
  have : IsScalarTower K E N := .of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K E (SeparableClosure F) x)
  have : IsGalois E N := .tower_top_of_isGalois K E N
  let μ := N.toIntermediateField.val
  have hι' (x : N) : τ' (τ (ι x)) = μ x := (compSeparableClosure_apply τ τ' _).symm.trans (hι x)
  -- The embedding `κ : N → Eˢ` between `ι : N → Kˢ` and `N ⊆ Fˢ`.
  let κ : N →ₐ[E] SeparableClosure E :=
    { toRingHom := (τ : SeparableClosure K →+* SeparableClosure E).comp ι
      commutes' x := τ'.injective <| (hι' _).trans (τ'.commutes x).symm }
  exact ((kerConj_globalWeilToRelative_globalWeilInclusion (ι := ι) (κ := κ) fun _ ↦ rfl).comp
      (globalWeilInclusion τ')).trans <|
    (kerConj_globalWeilToRelative_globalWeilInclusion (K := E) (ι := κ) (κ := μ)
      hι').relativeGlobalWeilInclusion.trans <|
      (kerConj_relativeGlobalWeilInclusion_comp K E N F).comp μ.globalWeilToRelative

/-- **A change of the embedding by an element of `W_K` is a conjugation.** Let `τ` and `τ'` be
embeddings of `Kˢ` in `Eˢ` with `τ = τ' ∘ σ`, for `σ` the image in the absolute Galois group of an
element `z` of `W_K`. Then `globalWeilInclusion τ'` is the conjugate of
`globalWeilInclusion τ` by an element of `W_K` that has the same image `σ` as `z`. -/
theorem exists_globalWeilInclusion_eq_conj {τ' : SeparableClosure K →ₐ[K] SeparableClosure E}
    (z : GlobalWeilGroup K) (hz : ∀ x, τ' (globalWeilToAbsolute K z x) = τ x) :
    ∃ z' : GlobalWeilGroup K, globalWeilToAbsolute K z' = globalWeilToAbsolute K z ∧
      ∀ w, globalWeilInclusion τ' w = z' * globalWeilInclusion τ w * z'⁻¹ := by
  obtain ⟨y, hy, h⟩ := exists_eq_conj_globalWeilInclusion τ'
    (φ := fun w ↦ z * globalWeilInclusion τ w * z⁻¹) fun N _ ι hι ↦ by
      let κ := N.toIntermediateField.val
      let s := ι.restrictNormalHom (globalWeilToAbsolute K z)⁻¹
      -- The embeddings `ι ∘ s` and `κ` correspond to each other under `τ`.
      have hs (x : N) : τ (ι.comp (s : N →ₐ[K] N) x) = κ x := by
        refine .trans (congrArg τ (ι.restrictNormalHom_commutes _ x)) ?_
        rw [← hz, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
        exact hι x
      have h := (ι.kerConj_globalWeilToRelative_comp (e := (ι.globalWeilToRelative z)⁻¹) (s := s)
        (by rw [map_inv, AlgHom.rightHom_globalWeilToRelative, ← map_inv])).comp
          (globalWeilInclusion τ)
      simp only [inv_inv, ← map_mul, ← map_inv] at h
      exact h.symm.trans (kerConj_globalWeilToRelative_globalWeilInclusion hs)
  refine ⟨y⁻¹ * z, by simp [hy], fun w ↦ ?_⟩
  have hw := h w
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc y⁻¹, mul_assoc y⁻¹, hw]
  group

end Construction

end TauCeti.ClassFieldTheory
