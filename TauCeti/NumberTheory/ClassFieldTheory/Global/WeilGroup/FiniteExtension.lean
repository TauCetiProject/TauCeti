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
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.GaloisClosure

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

* `exists_globalWeilToRelative_globalWeilInclusion_eq_conj`: it induces the inclusions
  `W_{L/E} → W_{L/K}`, up to conjugation by `C_L`.
* `exists_eq_conj_globalWeilInclusion`: this property determines it up to conjugation.
* `globalWeilToAbsolute_globalWeilInclusion`: it lies over the map of absolute Galois groups.
* `AlgHom.exists_globalWeilToRelative_eq_conj` (in the root namespace): the maps `W_K → W_{L/K}` for
  different embeddings of `L` in `Kˢ` differ by an inner automorphism.
* `isOpenEmbedding_globalWeilInclusion`, `range_globalWeilInclusion`,
  `index_range_globalWeilInclusion`: it is an open embedding onto the inverse image of
  `Gal(Eˢ/E)`, which has index `[E:K]`.
* `existsUnique_globalWeilInclusion_comp_eq`: a continuous homomorphism to `W_K` with values over
  `Gal(Eˢ/E)` factors uniquely through it.
* `relativeGlobalWeilToIdeleClass_globalWeilInclusion`,
  `relativeGlobalWeilHomEquiv_globalWeilInclusion_eq_baseChange`: compatibility with the norm of
  idele classes, and with the base change of Hecke characters.
* `exists_globalWeilInclusion_id_eq_conj`, `exists_globalWeilInclusion_comp_eq_conj`: for `E = K`
  it is a conjugation, and it is compatible in towers up to conjugation.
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

/-! ### Change of the embedding of a finite Galois extension -/

section Embedding

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

private theorem kerConj_globalWeilToRelative_comp (ι : L →ₐ[K] SeparableClosure K)
    {e : RelativeGlobalWeilGroup K L} {s : Gal(L/K)}
    (he : (relativeGlobalWeilExtension K L).rightHom e = s) :
    (relativeGlobalWeilExtension K L).KerConj (ι.comp (s : L →ₐ[K] L)).globalWeilToRelative
      fun w ↦ e⁻¹ * ι.globalWeilToRelative w * e := by
  have h := (kerConj_relativeGlobalWeilTransition_conj he).comp
    fun w ↦ e⁻¹ * ι.globalWeilToRelative w * e
  have h' (w) : e * (e⁻¹ * ι.globalWeilToRelative w * e) * e⁻¹ = ι.globalWeilToRelative w := by
    group
  simp only [h'] at h
  exact (GroupExtension.kerConj_iff.2 <|
    ι.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj (s : L →ₐ[K] L)).symm.trans h

/-- **The map `W_K → W_{L/K}` does not depend on the embedding of `L` in `Kˢ`**, up to an inner
automorphism of `W_{L/K}`. -/
theorem _root_.AlgHom.exists_globalWeilToRelative_eq_conj (ι ι' : L →ₐ[K] SeparableClosure K) :
    ∃ x : RelativeGlobalWeilGroup K L, ∀ w,
      ι'.globalWeilToRelative w = x * ι.globalWeilToRelative w * x⁻¹ := by
  obtain ⟨s, rfl⟩ := ι.exists_comp_eq_of_normal ι'
  obtain ⟨e, he⟩ := (relativeGlobalWeilExtension K L).rightHom_surjective s
  obtain ⟨c, hc⟩ := GroupExtension.kerConj_iff.1 (kerConj_globalWeilToRelative_comp ι he)
  exact ⟨(relativeGlobalWeilExtension K L).inl c * e⁻¹, fun w ↦ (hc w).trans (by group)⟩

/-- The composites of the maps `W_K → W_{L/K}` with a homomorphism to a commutative monoid do not
depend on the embedding of `L` in `Kˢ`. -/
theorem _root_.AlgHom.map_globalWeilToRelative_eq {A : Type*} [CommMonoid A]
    (ι ι' : L →ₐ[K] SeparableClosure K) (f : RelativeGlobalWeilGroup K L →* A)
    (w : GlobalWeilGroup K) : f (ι.globalWeilToRelative w) = f (ι'.globalWeilToRelative w) := by
  obtain ⟨x, hx⟩ := ι'.exists_globalWeilToRelative_eq_conj ι
  exact isConj_iff_eq.1 (f.map_isConj (isConj_iff.2 ⟨x, (hx w).symm⟩)).symm

end Embedding

/-! ### Finite Galois extensions of `K` that contain `E` -/

/-- An embedding whose image is contained in that of another embedding factors through it. -/
private theorem exists_comp_eq_of_fieldRange_le {F L M Ω : Type*} [Field F] [Field L] [Field M]
    [Field Ω] [Algebra F L] [Algebra F M] [Algebra F Ω] {κ : L →ₐ[F] Ω} {κ' : M →ₐ[F] Ω}
    (h : κ.fieldRange ≤ κ'.fieldRange) : ∃ j : L →ₐ[F] M, κ'.comp j = κ :=
  ⟨(κ'.equivFieldRange.symm : κ'.fieldRange →ₐ[F] M).comp
    ((IntermediateField.inclusion h).comp κ.equivFieldRange), AlgHom.ext fun x ↦
      congrArg Subtype.val (κ'.equivFieldRange.apply_symm_apply
        (IntermediateField.inclusion h (κ.equivFieldRange x)))⟩

section Construction

variable (τ : SeparableClosure K →ₐ[K] SeparableClosure E)

private theorem exists_algEquiv_eq :
    ∃ e : SeparableClosure K ≃ₐ[K] SeparableClosure E, ∀ x, e x = τ x := by
  -- `Eˢ` is separable over the separably closed field `Kˢ`.
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (SeparableClosure E) := .of_algHom τ
  have : Algebra.IsSeparable K (SeparableClosure E) := .trans K E _
  have : Algebra.IsSeparable (SeparableClosure K) (SeparableClosure E) :=
    Algebra.isSeparable_tower_top_of_isSeparable K _ _
  exact ⟨.ofBijective τ (IsSepClosed.algebraMap_bijective (SeparableClosure K) _), fun _ ↦ rfl⟩

/-- Every finite extension of `K` in `Eˢ` is contained in `τ(N)` for a finite Galois extension `N`
of `K` in `Kˢ` such that `τ(N)` contains `E`. -/
private theorem exists_tower (M : IntermediateField K (SeparableClosure E))
    [FiniteDimensional K M] :
    ∃ (N : FiniteGaloisIntermediateField K (SeparableClosure K)) (_ : Algebra E N)
      (_ : IsScalarTower K E N) (_ : IsGalois E N) (κ : N →ₐ[E] SeparableClosure E),
      (∀ x : N, τ x = κ x) ∧ ∀ y ∈ M, ∃ x, κ x = y := by
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  obtain ⟨e, he⟩ := exists_algEquiv_eq τ
  let σ : E →ₐ[K] SeparableClosure K :=
    (e.symm : SeparableClosure E →ₐ[K] SeparableClosure K).comp (IsScalarTower.toAlgHom K E _)
  have hσ (x : E) : τ (σ x) = algebraMap E _ x := (he _).symm.trans (e.apply_symm_apply _)
  let e' : SeparableClosure E →ₐ[K] SeparableClosure K := e.symm
  have : FiniteDimensional K (M.map e') := (M.equivMap e').toLinearEquiv.finiteDimensional
  have : FiniteDimensional K σ.fieldRange := σ.equivFieldRange.toLinearEquiv.finiteDimensional
  let N := FiniteGaloisIntermediateField.normalClosure K (M.map e' ⊔ σ.fieldRange)
  have hN : M.map e' ⊔ σ.fieldRange ≤ N.toIntermediateField :=
    FiniteGaloisIntermediateField.le_normalClosure K _
  let j : E →ₐ[K] N :=
    (IntermediateField.inclusion (le_sup_right.trans hN)).comp σ.equivFieldRange.toAlgHom
  let : Algebra E N := j.toRingHom.toAlgebra
  have : IsScalarTower K E N := .of_algHom j
  let κ : N →ₐ[E] SeparableClosure E :=
    { toRingHom := (τ : SeparableClosure K →+* SeparableClosure E).comp (algebraMap N _)
      commutes' := hσ }
  refine ⟨N, inferInstance, inferInstance, IsGalois.tower_top_of_isGalois K E N, κ, fun _ ↦ rfl,
    fun y hy ↦ ⟨⟨e.symm y, hN (le_sup_left (a := M.map e') ⟨y, hy, rfl⟩)⟩, ?_⟩⟩
  exact (he _).symm.trans (e.apply_symm_apply y)

/-- The form of `exists_tower` for a finite extension of `K` in `Kˢ`. -/
private theorem exists_tower_ge (M : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K M] :
    ∃ (N : FiniteGaloisIntermediateField K (SeparableClosure K)) (_ : Algebra E N)
      (_ : IsScalarTower K E N) (_ : IsGalois E N) (κ : N →ₐ[E] SeparableClosure E),
      (∀ x : N, τ x = κ x) ∧ M ≤ N.toIntermediateField := by
  have : FiniteDimensional K (M.map τ) := (M.equivMap τ).toLinearEquiv.finiteDimensional
  obtain ⟨N, i, i', i'', κ, hκ, h⟩ := exists_tower τ (M.map τ)
  refine ⟨N, i, i', i'', κ, hκ, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := h (τ x) ⟨x, hx, rfl⟩
  exact τ.injective ((hκ y).trans hy) ▸ y.property

/-! ### The construction -/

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
  have h₁ := exists_relativeGlobalWeilTransition_relativeGlobalWeilInclusion_eq_conj K E L M
  have h₂ := κ.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj j
  rw [← AlgHom.relativeGlobalWeilTransition_toAlgHom, hK,
    ← AlgHom.relativeGlobalWeilTransition_toAlgHom, hE] at h₁
  exact ((GroupExtension.kerConj_iff.2 h₁).comp κ.globalWeilToRelative).trans
    (GroupExtension.kerConj_iff.2 h₂).relativeGlobalWeilInclusion

variable {ι : L →ₐ[K] SeparableClosure K} {κ : L →ₐ[E] SeparableClosure E}
  {ι' : M →ₐ[K] SeparableClosure K} {κ' : M →ₐ[E] SeparableClosure E}

omit [NumberField K] [NumberField E] [NumberField L] [NumberField M] [IsGalois K L] [IsGalois E L]
  [IsGalois K M] [IsGalois E M] [IsScalarTower K E L] [IsScalarTower K E M] in
variable {τ} in
/-- An inclusion of images in `Kˢ` gives an embedding over `E`. -/
private theorem exists_algHom_comp_eq (hκ : ∀ x, τ (ι x) = κ x) (hκ' : ∀ x, τ (ι' x) = κ' x)
    (h : ι.fieldRange ≤ ι'.fieldRange) :
    ∃ j : L →ₐ[E] M, (∀ x, ι' (j x) = ι x) ∧ κ'.comp j = κ := by
  obtain ⟨j, hj⟩ := exists_comp_eq_of_fieldRange_le (κ := κ) (κ' := κ') <| by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
    exact ⟨y, (hκ' y).symm.trans ((congrArg τ hy).trans (hκ x))⟩
  exact ⟨j, fun x ↦ τ.injective ((hκ' _).trans ((DFunLike.congr_fun hj x).trans (hκ x).symm)), hj⟩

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
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K ι'.fieldRange := ι'.equivFieldRange.toLinearEquiv.finiteDimensional
  -- Both are the homomorphism through a common larger field `N`.
  obtain ⟨N, _, _, _, μ, hμ, hN⟩ := exists_tower_ge τ (ι.fieldRange ⊔ ι'.fieldRange)
  have hN' : N.toIntermediateField.val.fieldRange = N.toIntermediateField :=
    IntermediateField.fieldRange_val _
  obtain ⟨j, hj, rfl⟩ := exists_algHom_comp_eq (ι' := N.toIntermediateField.val) hκ hμ
    (le_sup_left.trans (hN.trans hN'.ge))
  obtain ⟨j', hj', rfl⟩ := exists_algHom_comp_eq (ι' := N.toIntermediateField.val) hκ' hμ
    (le_sup_right.trans (hN.trans hN'.ge))
  have hjj' : (j.restrictScalars K).comp k = (j'.restrictScalars K).comp k' :=
    AlgHom.ext fun x ↦ N.toIntermediateField.val.injective <|
      (hj (k x)).trans <| (DFunLike.congr_fun h x).trans (hj' (k' x)).symm
  have key {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
      [IsGalois K L] [IsGalois E L] (j : L →ₐ[E] N) (k : F →ₐ[K] L) :=
    ((kerConj_transition (K := K) μ j).relativeGlobalWeilTransition k).symm.trans <|
      (GroupExtension.kerConj_iff.2 <|
        k.exists_relativeGlobalWeilTransition_comp_eq_conj (j.restrictScalars K)).comp
          fun w ↦ relativeGlobalWeilInclusion K E N (μ.globalWeilToRelative w)
  exact (key j k).trans (hjj' ▸ (key j' k').symm)

private theorem exists_globalWeilInclusion :
    ∃ φ : GlobalWeilGroup E →ₜ* GlobalWeilGroup K,
      ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
        [IsGalois K L] [IsGalois E L] (ι : L →ₐ[K] SeparableClosure K)
        (κ : L →ₐ[E] SeparableClosure E), (∀ x, τ (ι x) = κ x) →
        (relativeGlobalWeilExtension K L).KerConj (fun w ↦ ι.globalWeilToRelative (φ w))
          fun w ↦ relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w) := by
  choose N _ _ _ κ hκ hN using fun F : FiniteGaloisIntermediateField K (SeparableClosure K) ↦
    exists_tower_ge τ F.toIntermediateField
  let k (F) := IntermediateField.inclusion (hN F)
  obtain ⟨φ, hφ⟩ := exists_forall_globalWeilToRelative_eq_conj
    (fun F ↦ (k F).relativeGlobalWeilTransition.comp
      ((relativeGlobalWeilInclusion K E (N F)).comp (κ F).globalWeilToRelative))
    fun F F' h ↦ GroupExtension.kerConj_iff.1 <|
      ((GroupExtension.kerConj_iff.2 <|
        (IntermediateField.inclusion h).exists_relativeGlobalWeilTransition_comp_eq_conj
          (k F')).comp fun w ↦
            relativeGlobalWeilInclusion K E (N F') ((κ F').globalWeilToRelative w)).trans <|
        kerConj_of_comp_eq (ι := (N F').toIntermediateField.val)
          (ι' := (N F).toIntermediateField.val) (hκ F') (hκ F) (AlgHom.ext fun _ ↦ rfl)
  refine ⟨φ, fun L _ _ _ _ _ _ _ ι κ' hκ' ↦ ?_⟩
  -- Compare with the image `F` of `ι`, for which this holds by construction.
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois K ι.fieldRange := .of_algEquiv ι.equivFieldRange
  obtain ⟨F, hF⟩ : ∃ F : FiniteGaloisIntermediateField K (SeparableClosure K),
      F.toIntermediateField = ι.fieldRange := ⟨{ ι.fieldRange with }, rfl⟩
  let i : L →ₐ[K] F := (IntermediateField.inclusion hF.ge).comp ι.equivFieldRange.toAlgHom
  have h₁ := GroupExtension.kerConj_iff.2 <|
    F.toIntermediateField.val.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj i
  have h₂ := (GroupExtension.kerConj_iff.2 (hφ F)).relativeGlobalWeilTransition i
  have h₃ := (GroupExtension.kerConj_iff.2 <|
    i.exists_relativeGlobalWeilTransition_comp_eq_conj (k F)).comp fun w ↦
      relativeGlobalWeilInclusion K E (N F) ((κ F).globalWeilToRelative w)
  have h₄ := kerConj_of_comp_eq (ι := (N F).toIntermediateField.val) (k := (k F).comp i)
    (k' := AlgHom.id K L) (hκ F) hκ' (AlgHom.ext fun _ ↦ rfl)
  have h₅ := (GroupExtension.kerConj_iff.2 <|
    AlgHom.exists_relativeGlobalWeilTransition_id_eq_conj K L).comp fun w ↦
      relativeGlobalWeilInclusion K E L (κ'.globalWeilToRelative w)
  exact (h₁.symm.comp φ).trans (h₂.trans (h₃.trans (h₄.trans h₅)))

/-- **The homomorphism `W_E → W_K`** from the global Weil group of a finite extension `E` of `K`,
for an embedding `τ : Kˢ → Eˢ` over `K`. It is a continuous homomorphism that induces the inclusions
`W_{L/E} → W_{L/K}` up to conjugation
(`exists_globalWeilToRelative_globalWeilInclusion_eq_conj`). It is a choice, unique up to
conjugation by an element of `W_K` with trivial image in the absolute Galois group
(`exists_eq_conj_globalWeilInclusion`). -/
def globalWeilInclusion : GlobalWeilGroup E →ₜ* GlobalWeilGroup K :=
  (exists_globalWeilInclusion τ).choose

variable {τ}

private theorem kerConj_globalWeilInclusion (hκ : ∀ x, τ (ι x) = κ x) :
    (relativeGlobalWeilExtension K L).KerConj
      (fun w ↦ ι.globalWeilToRelative (globalWeilInclusion τ w))
      fun w ↦ relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w) :=
  (exists_globalWeilInclusion τ).choose_spec L ι κ hκ

/-- **The homomorphism `W_E → W_K` induces the inclusions `W_{L/E} → W_{L/K}`**, up to conjugation
by an element of `C_L`. Here `L ⊇ E` is a finite Galois extension of `K`, with embeddings
`ι : L → Kˢ` and `κ : L → Eˢ` that correspond to each other under `τ`. -/
theorem exists_globalWeilToRelative_globalWeilInclusion_eq_conj (hκ : ∀ x, τ (ι x) = κ x) :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w, ι.globalWeilToRelative (globalWeilInclusion τ w) =
      (relativeGlobalWeilExtension K L).inl c *
        relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w) *
          ((relativeGlobalWeilExtension K L).inl c)⁻¹ :=
  GroupExtension.kerConj_iff.1 (kerConj_globalWeilInclusion hκ)

variable (ι κ) in
/-- On homomorphisms from `W_{L/K}` to a commutative monoid, the homomorphism `W_E → W_K` induces
the restriction along `W_{L/E} → W_{L/K}`. Here the embeddings of `L` in `Kˢ` and `Eˢ` are
arbitrary. -/
theorem map_globalWeilToRelative_globalWeilInclusion {A : Type*} [CommMonoid A]
    (f : RelativeGlobalWeilGroup K L →* A) (w : GlobalWeilGroup E) :
    f (ι.globalWeilToRelative (globalWeilInclusion τ w)) =
      f (relativeGlobalWeilInclusion K E L (κ.globalWeilToRelative w)) := by
  obtain ⟨e, he⟩ := exists_algEquiv_eq τ
  -- The embedding that corresponds to `κ` under `τ`.
  let ι₀ : L →ₐ[K] SeparableClosure K :=
    (e.symm : SeparableClosure E →ₐ[K] SeparableClosure K).comp (κ.restrictScalars K)
  have hκ (x : L) : τ (ι₀ x) = κ x := (he _).symm.trans (e.apply_symm_apply _)
  exact (ι.map_globalWeilToRelative_eq ι₀ f _).trans ((kerConj_globalWeilInclusion hκ).map_eq f w)

variable (τ) in
/-- **Uniqueness of the homomorphism `W_E → W_K`.** A map `φ : W_E → W_K` that induces the
inclusions `W_{N/E} → W_{N/K}` up to conjugation by the `C_N`, for the finite Galois extensions
`N ⊇ E` of `K` in `Kˢ`, is the conjugate of `globalWeilInclusion τ` by an element of `W_K` with
trivial image in the absolute Galois group. -/
theorem exists_eq_conj_globalWeilInclusion {φ : GlobalWeilGroup E → GlobalWeilGroup K}
    (hφ : ∀ (N : FiniteGaloisIntermediateField K (SeparableClosure K)) [Algebra E N]
      [IsScalarTower K E N] [IsGalois E N] (κ : N →ₐ[E] SeparableClosure E),
      (∀ x : N, τ x = κ x) → ∃ c : IdeleClassGroup (𝓞 N) N, ∀ w,
        N.toIntermediateField.val.globalWeilToRelative (φ w) =
          (relativeGlobalWeilExtension K N).inl c *
            relativeGlobalWeilInclusion K E N (κ.globalWeilToRelative w) *
              ((relativeGlobalWeilExtension K N).inl c)⁻¹) :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ w, φ w = z * globalWeilInclusion τ w * z⁻¹ := by
  refine exists_eq_conj_of_forall_globalWeilToRelative_eq_conj fun F ↦ ?_
  obtain ⟨N, _, _, _, κ, hκ, hFN⟩ := exists_tower_ge τ F.toIntermediateField
  have h := (GroupExtension.kerConj_iff.2 (hφ N κ hκ)).trans
    (kerConj_globalWeilInclusion (ι := N.toIntermediateField.val) hκ).symm
  -- The maps to `W_{F/K}` factor through `W_{N/K}`, up to conjugation.
  have hF := GroupExtension.kerConj_iff.2 <| N.toIntermediateField.val
    |>.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj
      (IntermediateField.inclusion hFN)
  exact GroupExtension.kerConj_iff.1 <| (hF.symm.comp φ).trans <|
    (h.relativeGlobalWeilTransition (IntermediateField.inclusion hFN)).trans
      (hF.comp (globalWeilInclusion τ))

/-! ### The map of absolute Galois groups -/

omit [NumberField K] [NumberField E] [NumberField L] in
private theorem restrictNormalHom_absoluteGaloisGroupMap (hκ : ∀ x, τ (ι x) = κ x)
    (g : AbsoluteGaloisGroup E) :
    ι.restrictNormalHom (absoluteGaloisGroupMap τ g) =
      AlgEquiv.restrictScalarsHom K (κ.restrictNormalHom g) :=
  ι.restrictNormalHom_eq_iff.2 fun x ↦ τ.injective <| show τ _ = τ _ by
    rw [absoluteGaloisGroupMap_commutes, hκ, hκ, AlgEquiv.restrictScalarsHom_apply,
      AlgEquiv.restrictScalars_apply, AlgHom.restrictNormalHom_commutes]

private theorem rightHom_globalWeilToRelative_globalWeilInclusion (hκ : ∀ x, τ (ι x) = κ x)
    (w : GlobalWeilGroup E) :
    (relativeGlobalWeilExtension K L).rightHom (ι.globalWeilToRelative (globalWeilInclusion τ w)) =
      AlgEquiv.restrictScalarsHom K (κ.restrictNormalHom (globalWeilToAbsolute E w)) := by
  rw [(kerConj_globalWeilInclusion hκ).rightHom_eq, rightHom_relativeGlobalWeilInclusion,
    AlgHom.rightHom_globalWeilToRelative, AlgEquiv.restrictScalarsHom_apply]

variable (τ) in
/-- **The homomorphism `W_E → W_K` lies over the map of absolute Galois groups**
`Gal(Eˢ/E) → Gal(Kˢ/K)` along `τ`. -/
@[simp]
theorem globalWeilToAbsolute_globalWeilInclusion (w : GlobalWeilGroup E) :
    globalWeilToAbsolute K (globalWeilInclusion τ w) =
      absoluteGaloisGroupMap τ (globalWeilToAbsolute E w) := by
  refine inv_mul_eq_one.1 (TauCeti.eq_one_of_forall_restrictNormalHom_eq_one fun F ↦ ?_)
  obtain ⟨N, _, _, _, κ, hκ, hFN⟩ := exists_tower_ge τ F.toIntermediateField
  rw [← IntermediateField.restrictNormalHom_inclusion hFN,
    ← IntermediateField.restrictNormalHom_val, map_mul, map_inv,
    ← AlgHom.rightHom_globalWeilToRelative, rightHom_globalWeilToRelative_globalWeilInclusion hκ,
    restrictNormalHom_absoluteGaloisGroupMap hκ, inv_mul_cancel, map_one]

/-! ### The topology and the image -/

variable (τ) in
/-- The homomorphism `W_E → W_K` is a proper map. -/
theorem isProperMap_globalWeilInclusion : IsProperMap (globalWeilInclusion τ) := by
  obtain ⟨N, _, _, _, κ, hκ, -⟩ := exists_tower_ge τ ⊥
  let ι := N.toIntermediateField.val
  obtain ⟨c, hc⟩ := exists_globalWeilToRelative_globalWeilInclusion_eq_conj (ι := ι) hκ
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
  obtain ⟨N, _, _, _, κ, hκ, hFN⟩ := exists_tower τ (F.toIntermediateField.restrictScalars K)
  -- `F` embeds into `N` over `E`, and the image of `w` in `W_{N/E}` is trivial.
  obtain ⟨j, hj⟩ := exists_comp_eq_of_fieldRange_le (κ := F.toIntermediateField.val) (κ' := κ)
    fun y hy ↦ hFN y (F.toIntermediateField.fieldRange_val.le hy)
  have hN : κ.globalWeilToRelative w = 1 :=
    (map_eq_one_iff _ (relativeGlobalWeilInclusion_injective K E N)).1 <|
      ((kerConj_globalWeilInclusion (ι := N.toIntermediateField.val) hκ).eq_one_iff w).1 <| by
        rw [hw, map_one]
  have h := (GroupExtension.kerConj_iff.2 <|
    κ.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj j).eq_one_iff w
  rw [hj] at h
  exact h.1 (by rw [hN, map_one])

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
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  obtain ⟨N, _, _, _, μ, hμ, hN⟩ := exists_tower_ge τ (F.toIntermediateField ⊔ ι.fieldRange)
  let ν := N.toIntermediateField.val
  obtain ⟨j, hj, -⟩ := exists_algHom_comp_eq (ι' := ν) hκ hμ
    (le_sup_right.trans (hN.trans N.toIntermediateField.fieldRange_val.ge))
  obtain ⟨c, hc⟩ := exists_globalWeilToRelative_globalWeilInclusion_eq_conj (ι := ν) hμ
  let C := (relativeGlobalWeilExtension K N).inl c
  -- The image of `x` in `Gal(N/K)` fixes `E`, because its image in `Gal(L/K)` does.
  have hfix : C⁻¹ * ν.globalWeilToRelative x * C ∈ (relativeGlobalWeilInclusion K E N :
      RelativeGlobalWeilGroup E N →* RelativeGlobalWeilGroup K N).range := by
    rw [Subgroup.mem_comap, range_relativeGlobalWeilInclusion, Subgroup.mem_comap,
      range_restrictScalarsHom_eq_embeddingSubgroup, mem_embeddingSubgroup_iff] at hx
    rw [range_relativeGlobalWeilInclusion, Subgroup.mem_comap,
      range_restrictScalarsHom_eq_embeddingSubgroup, mem_embeddingSubgroup_iff]
    intro y
    have hy : globalWeilToAbsolute K x (ι (algebraMap E L y)) = ι (algebraMap E L y) := by
      rw [← ι.restrictNormalHom_commutes, ← AlgHom.rightHom_globalWeilToRelative]
      exact congrArg ι (hx y)
    rw [← hj, j.commutes] at hy
    have hC : (relativeGlobalWeilExtension K N).rightHom (C⁻¹ * ν.globalWeilToRelative x * C) =
        ν.restrictNormalHom (globalWeilToAbsolute K x) := by
      simp [C]
    exact ν.injective <| (congrArg ν (DFunLike.congr_fun hC _)).trans <|
      (ν.restrictNormalHom_commutes _ _).trans hy
  obtain ⟨y, hy⟩ := hfix
  obtain ⟨w, rfl⟩ := μ.isOpenQuotientMap_globalWeilToRelative.surjective y
  have hw : ν.globalWeilToRelative (globalWeilInclusion τ w / x) = 1 := by
    rw [map_div, hc, div_eq_one]
    -- `hy` reads the inclusion as a homomorphism of groups.
    rw [show relativeGlobalWeilInclusion K E N (μ.globalWeilToRelative w) = _ from hy]
    simp only [C]
    group
  refine ⟨_, ⟨w, rfl⟩, hF ?_⟩
  exact ((GroupExtension.kerConj_iff.2 <|
    ν.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj
      (IntermediateField.inclusion (le_sup_left.trans hN))).eq_one_iff _).1 (by rw [hw, map_one])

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
    obtain ⟨N, _, _, _, κ, hκ, -⟩ := exists_tower_ge τ ⊥
    rw [range_globalWeilInclusion_eq_comap (ι := N.toIntermediateField.val) fun x ↦
      (hκ _).trans (κ.commutes x), Subgroup.mem_comap,
      range_relativeGlobalWeilInclusion, Subgroup.mem_comap]
    exact ⟨κ.restrictNormalHom g,
      (restrictNormalHom_absoluteGaloisGroupMap (ι := N.toIntermediateField.val) hκ g).symm.trans <|
        (congrArg _ hg).trans (AlgHom.rightHom_globalWeilToRelative _ x).symm⟩

variable (τ) in
/-- The index of `W_E` in `W_K` is `[E:K]`. -/
theorem index_range_globalWeilInclusion :
    (globalWeilInclusion τ : GlobalWeilGroup E →* GlobalWeilGroup K).range.index =
      Module.finrank K E := by
  obtain ⟨N, _, _, _, κ, hκ, -⟩ := exists_tower_ge τ ⊥
  rw [range_globalWeilInclusion_eq_comap (ι := N.toIntermediateField.val) fun x ↦
      (hκ _).trans (κ.commutes x)]
  exact (Subgroup.index_comap_of_surjective _
    N.toIntermediateField.val.isOpenQuotientMap_globalWeilToRelative.surjective).trans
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

/-- **Restriction to a finite extension is base change of Hecke characters**: the quasicharacter of
`W_K` attached to a Hecke character `χ` of `K` restricts on `W_E` to the quasicharacter attached to
the base change of `χ` to `E`. -/
theorem relativeGlobalWeilHomEquiv_globalWeilInclusion_eq_baseChange (χ : HeckeCharacter K)
    (w : GlobalWeilGroup E) :
    relativeGlobalWeilHomEquiv K L ℂˣ χ (ι.globalWeilToRelative (globalWeilInclusion τ w)) =
      relativeGlobalWeilHomEquiv E L ℂˣ (HeckeCharacter.baseChange E χ)
        (κ.globalWeilToRelative w) :=
  (map_globalWeilToRelative_globalWeilInclusion ι κ
    (relativeGlobalWeilHomEquiv K L ℂˣ χ : RelativeGlobalWeilGroup K L →* ℂˣ) w).trans
      (relativeGlobalWeilHomEquiv_relativeGlobalWeilInclusion_eq_baseChange E χ _)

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
  exists_eq_conj_of_forall_globalWeilToRelative_eq_conj (φ := id) fun F ↦
    GroupExtension.kerConj_iff.1 <|
      (kerConj_globalWeilInclusion (ι := F.toIntermediateField.val)
        (κ := F.toIntermediateField.val) fun _ ↦ rfl).trans <|
          (GroupExtension.kerConj_iff.2 <| exists_relativeGlobalWeilInclusion_self_eq_conj K F).comp
            F.toIntermediateField.val.globalWeilToRelative

variable (τ) in
/-- **The homomorphisms `W_F → W_E → W_K` are compatible in towers** `K ⊆ E ⊆ F`, up to conjugation
by an element of `W_K` with trivial image in the absolute Galois group. -/
theorem exists_globalWeilInclusion_comp_eq_conj {F : Type} [Field F] [NumberField F] [Algebra K F]
    [Algebra E F] [IsScalarTower K E F] (τ' : SeparableClosure E →ₐ[E] SeparableClosure F) :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧
      ∀ w, globalWeilInclusion τ (globalWeilInclusion τ' w) =
        z * globalWeilInclusion (compSeparableClosure τ τ') w * z⁻¹ := by
  refine exists_eq_conj_globalWeilInclusion (compSeparableClosure τ τ') fun N _ _ _ μ hμ ↦ ?_
  let : Algebra E N := ((algebraMap F N).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F N := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K E N := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K F N, IsScalarTower.algebraMap_apply K E F,
      ← IsScalarTower.algebraMap_apply E F N]
  have : IsGalois E N := IsGalois.tower_top_of_isGalois K E N
  replace hμ (x : N) : τ' (τ x) = μ x := (compSeparableClosure_apply τ τ' _).symm.trans (hμ x)
  have hE (x : E) : τ (algebraMap E N x : N) = algebraMap E _ x :=
    τ'.injective <| show τ' _ = τ' _ by
      rw [hμ, τ'.commutes, IsScalarTower.algebraMap_apply E F N, μ.commutes,
        ← IsScalarTower.algebraMap_apply E F]
  -- The embedding `κ : N → Eˢ` between `N → Kˢ` and `μ : N → Fˢ`.
  let κ : N →ₐ[E] SeparableClosure E :=
    { toRingHom := (τ : SeparableClosure K →+* SeparableClosure E).comp (algebraMap N _)
      commutes' := hE }
  exact GroupExtension.kerConj_iff.1 <|
    ((kerConj_globalWeilInclusion (ι := N.toIntermediateField.val) (κ := κ) fun _ ↦ rfl).comp
      (globalWeilInclusion τ')).trans <|
    (kerConj_globalWeilInclusion (K := E) (ι := κ) (κ := μ) hμ).relativeGlobalWeilInclusion.trans <|
      (GroupExtension.kerConj_iff.2 <|
        exists_relativeGlobalWeilInclusion_comp_eq_conj K E N F).comp μ.globalWeilToRelative

/-- **A change of the embedding by an element of `W_K` is a conjugation.** Let `τ` and `τ'` be
embeddings of `Kˢ` in `Eˢ` with `τ = τ' ∘ σ`, for `σ` the image in the absolute Galois group of an
element `z` of `W_K`. Then `globalWeilInclusion τ'` is the conjugate of
`globalWeilInclusion τ` by an element of `W_K` that has the same image `σ` as `z`. -/
theorem exists_globalWeilInclusion_eq_conj {τ' : SeparableClosure K →ₐ[K] SeparableClosure E}
    (z : GlobalWeilGroup K) (hz : ∀ x, τ' (globalWeilToAbsolute K z x) = τ x) :
    ∃ z' : GlobalWeilGroup K, globalWeilToAbsolute K z' = globalWeilToAbsolute K z ∧
      ∀ w, globalWeilInclusion τ' w = z' * globalWeilInclusion τ w * z'⁻¹ := by
  obtain ⟨y, hy, h⟩ := exists_eq_conj_globalWeilInclusion τ'
    (φ := fun w ↦ z * globalWeilInclusion τ w * z⁻¹) fun N _ _ _ κ hκ ↦ by
      let ι := N.toIntermediateField.val
      let s := ι.restrictNormalHom (globalWeilToAbsolute K z)⁻¹
      -- The embeddings `ι ∘ s` and `κ` correspond to each other under `τ`.
      have hs (x : N) : τ (ι.comp (s : N →ₐ[K] N) x) = κ x := by
        refine .trans (congrArg τ (ι.restrictNormalHom_commutes _ x)) ?_
        rw [← hz, ← hκ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
        rfl -- `ι` is the inclusion of `N` in `Kˢ`.
      have h := (kerConj_globalWeilToRelative_comp ι (e := (ι.globalWeilToRelative z)⁻¹) (s := s)
        (by rw [map_inv, AlgHom.rightHom_globalWeilToRelative, ← map_inv])).comp
          (globalWeilInclusion τ)
      simp only [inv_inv, ← map_mul, ← map_inv] at h
      exact GroupExtension.kerConj_iff.1 (h.symm.trans (kerConj_globalWeilInclusion hs))
  refine ⟨y⁻¹ * z, by simp [hy], fun w ↦ ?_⟩
  have hw := h w
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc y⁻¹, mul_assoc y⁻¹, hw]
  group

end Construction

end TauCeti.ClassFieldTheory
