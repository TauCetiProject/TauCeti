/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Functoriality
public import TauCeti.FieldTheory.IntermediateField.FilteredColimit
public import TauCeti.FieldTheory.IntermediateField.Inclusion
public import Mathlib.FieldTheory.KrullTopology

/-!
# Finite levels of the Galois action on étale cohomology

Let `X` be a scheme over a field `k`, `Ω/k` a field extension, `F` an abelian sheaf on the small
étale site of `X`, and write `X_E = X ×_{Spec k} Spec E` for an extension `E` of `k`. For the
intermediate fields `E` of `Ω/k` that are finite over `k`, the pullbacks
`Hⁿ(X_E, pr⁻¹ F) → Hⁿ(X_Ω, pr⁻¹ F)` along the projections `X_Ω ⟶ X_E` form a cocone
(`TauCeti.smallEtaleFiniteLevelCocone`) over the directed system
(`TauCeti.smallEtaleFiniteLevelDiagram`) of the groups `Hⁿ(X_E, pr⁻¹ F)` and the pullbacks
between them.

This file compares these pullbacks with the action `ρ(σ) = (σ_X)^♮` of `σ ∈ Gal(Ω/k)` on
`Hⁿ(X_Ω, pr⁻¹ F)` (`TauCeti.smallEtaleGaloisAction`):

* `ρ(σ)` sends the pullback of `y ∈ Hⁿ(X_E, pr⁻¹ F)` along the projection of `ι : E → Ω` to the
  pullback of `y` along the projection of `σ ∘ ι`
  (`TauCeti.smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap_eq_comp`). Hence it
  carries the image of the finite level `E` into that of `σ(E)`.
* The subgroup `Gal(Ω/E)` fixes the image of the level `E`
  (`TauCeti.smallEtaleGaloisAction_smallEtaleCoverMapOver_val_of_mem_fixingSubgroup`).
* Consequently the classes pulled back from some finite level form a `Gal(Ω/k)`-stable subgroup
  (`TauCeti.smallEtaleFiniteLevelSubgroup`, `TauCeti.mem_smallEtaleFiniteLevelSubgroup_iff`,
  `TauCeti.smallEtaleGaloisAction_mem_smallEtaleFiniteLevelSubgroup`), each of whose elements has
  an open stabiliser for the Krull topology (`TauCeti.isOpen_smallEtaleGaloisStabilizer`).
  For the separable closure `Ω = k^sep`, the same holds for the absolute Galois group `G_k` acting
  through restriction (`TauCeti.isOpen_smallEtaleAbsoluteGaloisStabilizer`).

When `X` is quasi-compact and quasi-separated and `Ω = k^sep`, the cocone is a colimit, because
`X_{k^sep}` is the limit of the `X_E` along affine transition maps and étale cohomology commutes
with such limits (Stacks, Theorem 59.51.3). Every class of `Hⁿ(X_{k^sep}, pr⁻¹ F)` then lies in
`TauCeti.smallEtaleFiniteLevelSubgroup`, so that `Hⁿ(X_{k^sep}, pr⁻¹ F)` is a discrete
`G_k`-module. The limit theorem is not proved here. This description of `Hⁿ(X_{k^sep}, pr⁻¹ F)` by
finite levels is the case of the geometric point `Spec k^sep ⟶ Spec k` in the proof of Stacks,
Theorem 59.53.1 (Tag 03Q9), which computes a stalk of a higher direct image as the colimit of the
cohomology over the étale neighbourhoods of the point.

## References

* The Stacks Project, [Tag 09YQ](https://stacks.math.columbia.edu/tag/09YQ), étale cohomology
  of a limit of schemes, [Tag 03Q9](https://stacks.math.columbia.edu/tag/03Q9), stalks of higher
  direct images, and its proof, and [Tag 03QW](https://stacks.math.columbia.edu/tag/03QW), the
  Galois action at a geometric point.
* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6 and Corollary 3.7.5.
-/

public section

universe w u

open CategoryTheory Limits AlgebraicGeometry TauCeti.IntermediateField

namespace TauCeti

noncomputable section

section FiniteLevel

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of k))
variable [∀ E : FiniteSubextension k Ω,
    HasExt.{w} (Sheaf ((genericFiber k E.val toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- **The finite levels of the étale cohomology of `X_Ω`.** For a scheme `X` over a field `k`, a
field extension `Ω/k` and an abelian sheaf `F` on the small étale site of `X`, the directed system
indexed by the intermediate fields `E` of `Ω/k` finite over `k` that sends `E` to
`Hⁿ(X_E, pr⁻¹ F)`, with the pullbacks along the projections `X_{E'} ⟶ X_E` for `E ≤ E'` as
transition maps. -/
@[expose]
def smallEtaleFiniteLevelDiagram (n : ℕ) : FiniteSubextension k Ω ⥤ AddCommGrpCat.{w} where
  obj E := AddCommGrpCat.of
    (Sheaf.H (((genericFiberι k E.val toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n)
  map {E E'} f := AddCommGrpCat.ofHom
    ((genericFiberι k E.val toBase).smallEtaleCoverMapOver (genericFiberι k E'.val toBase)
      (genericFiberMap k (_root_.IntermediateField.inclusion (leOfHom f)) toBase)
      (genericFiberMap_genericFiberι k _ toBase) F n)
  map_id E := by
    ext x
    simp only [_root_.IntermediateField.inclusion_self, smallEtaleCoverMapOver_genericFiberMap_id,
      AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
  map_comp {E₁ E₂ E₃} f g := by
    ext x
    have h : _root_.IntermediateField.inclusion (leOfHom (f ≫ g)) =
        (_root_.IntermediateField.inclusion (leOfHom g)).comp
          (_root_.IntermediateField.inclusion (leOfHom f)) :=
      (_root_.IntermediateField.inclusion_comp_inclusion (leOfHom f) (leOfHom g)).symm
    simp only [h, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
      Function.comp_apply]
    exact smallEtaleCoverMapOver_genericFiberMap_comp k toBase _ _ F x

/-- The value of `TauCeti.smallEtaleFiniteLevelDiagram` at `E` is `Hⁿ(X_E, pr⁻¹ F)`. -/
lemma smallEtaleFiniteLevelDiagram_obj {n : ℕ} (E : FiniteSubextension k Ω) :
    (smallEtaleFiniteLevelDiagram k Ω toBase F n).obj E = AddCommGrpCat.of
      (Sheaf.H (((genericFiberι k E.val toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :=
  (rfl)

/-- The transition maps of `TauCeti.smallEtaleFiniteLevelDiagram` are the pullbacks along the
projections `X_{E'} ⟶ X_E`. -/
@[simp]
lemma smallEtaleFiniteLevelDiagram_map_hom {n : ℕ} {E E' : FiniteSubextension k Ω} (f : E ⟶ E') :
    ((smallEtaleFiniteLevelDiagram k Ω toBase F n).map f).hom =
      (genericFiberι k E.val toBase).smallEtaleCoverMapOver (genericFiberι k E'.val toBase)
        (genericFiberMap k (_root_.IntermediateField.inclusion (leOfHom f)) toBase)
        (genericFiberMap_genericFiberι k _ toBase) F n :=
  (rfl)

variable [HasExt.{w} (Sheaf ((genericFiber k Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **The finite levels map to the cohomology of `X_Ω`.** The cocone over
`TauCeti.smallEtaleFiniteLevelDiagram` with vertex `Hⁿ(X_Ω, pr⁻¹ F)` whose leg at a finite
intermediate field `E` is the pullback along the projection `X_Ω ⟶ X_E`. -/
@[expose]
def smallEtaleFiniteLevelCocone (n : ℕ) : Cocone (smallEtaleFiniteLevelDiagram k Ω toBase F n) where
  pt := AddCommGrpCat.of
    (Sheaf.H (((genericFiberι k Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n)
  ι :=
    { app E := AddCommGrpCat.ofHom
        ((genericFiberι k E.val toBase).smallEtaleCoverMapOver (genericFiberι k Ω toBase)
          (genericFiberMap k E.val.val toBase) (genericFiberMap_genericFiberι k _ toBase) F n)
      naturality {E E'} f := by
        have h : E.val.val = E'.val.val.comp (_root_.IntermediateField.inclusion (leOfHom f)) :=
          (_root_.IntermediateField.val_comp_inclusion (leOfHom f)).symm
        simp only [smallEtaleFiniteLevelDiagram, Functor.const_obj_obj, Functor.const_obj_map,
          Category.comp_id, h]
        ext x
        simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
          Function.comp_apply]
        exact (smallEtaleCoverMapOver_genericFiberMap_comp k toBase _ _ F x).symm }

/-- The vertex of `TauCeti.smallEtaleFiniteLevelCocone` is `Hⁿ(X_Ω, pr⁻¹ F)`. -/
lemma smallEtaleFiniteLevelCocone_pt {n : ℕ} :
    (smallEtaleFiniteLevelCocone k Ω toBase F n).pt = AddCommGrpCat.of
      (Sheaf.H (((genericFiberι k Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :=
  (rfl)

/-- The leg of `TauCeti.smallEtaleFiniteLevelCocone` at `E` is the pullback along the projection
`X_Ω ⟶ X_E`. -/
@[simp]
lemma smallEtaleFiniteLevelCocone_ι_app_hom {n : ℕ} (E : FiniteSubextension k Ω) :
    ((smallEtaleFiniteLevelCocone k Ω toBase F n).ι.app E).hom =
      (genericFiberι k E.val toBase).smallEtaleCoverMapOver (genericFiberι k Ω toBase)
        (genericFiberMap k E.val.val toBase) (genericFiberMap_genericFiberι k _ toBase) F n :=
  (rfl)

omit [∀ E : FiniteSubextension k Ω,
    HasExt.{w} (Sheaf ((genericFiber k E.val toBase).left.smallEtaleTopology) AddCommGrpCat.{u})] in
/-- **`Gal(Ω/E)` fixes the classes pulled back from `X_E`.** An automorphism `σ ∈ Gal(Ω/k)` fixing
an intermediate field `E` pointwise fixes the pullback to `X_Ω` of every class of
`Hⁿ(X_E, pr⁻¹ F)`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMapOver_val_of_mem_fixingSubgroup {n : ℕ}
    {E : _root_.IntermediateField k Ω} {σ : Ω ≃ₐ[k] Ω} (hσ : σ ∈ E.fixingSubgroup)
    [HasExt.{w} (Sheaf ((genericFiber k E toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
    (y : Sheaf.H (((genericFiberι k E toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction k Ω toBase F n σ
        ((genericFiberι k E toBase).smallEtaleCoverMapOver (genericFiberι k Ω toBase)
          (genericFiberMap k E.val toBase) (genericFiberMap_genericFiberι k _ toBase) F n y) =
      (genericFiberι k E toBase).smallEtaleCoverMapOver (genericFiberι k Ω toBase)
        (genericFiberMap k E.val toBase) (genericFiberMap_genericFiberι k _ toBase) F n y :=
  smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap_of_comp_eq k toBase E.val
    (AlgHom.ext fun x ↦ (_root_.IntermediateField.mem_fixingSubgroup_iff E σ).1 hσ x x.property) F y

/-- **The classes coming from a finite level.** The subgroup of `Hⁿ(X_Ω, pr⁻¹ F)` generated by
the images of the pullbacks along the projections `X_Ω ⟶ X_E`, for the intermediate fields `E` of
`Ω/k` finite over `k`. Its elements are exactly the classes pulled back from a single finite level
(`TauCeti.mem_smallEtaleFiniteLevelSubgroup_iff`). -/
def smallEtaleFiniteLevelSubgroup (n : ℕ) :
    AddSubgroup (Sheaf.H (((genericFiberι k Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F)
      n) :=
  ⨆ E : FiniteSubextension k Ω,
    ((genericFiberι k E.val toBase).smallEtaleCoverMapOver (genericFiberι k Ω toBase)
      (genericFiberMap k E.val.val toBase) (genericFiberMap_genericFiberι k _ toBase) F n).range

/-- A class lies in `TauCeti.smallEtaleFiniteLevelSubgroup` if and only if it is pulled back from
`X_E` for one intermediate field `E` finite over `k`: the finite levels form a directed system. -/
theorem mem_smallEtaleFiniteLevelSubgroup_iff {n : ℕ}
    {x : Sheaf.H (((genericFiberι k Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n} :
    x ∈ smallEtaleFiniteLevelSubgroup k Ω toBase F n ↔
      ∃ (E : FiniteSubextension k Ω)
        (y : Sheaf.H (((genericFiberι k E.val toBase).smallEtalePullback AddCommGrpCat.{u}).obj F)
          n),
        (genericFiberι k E.val toBase).smallEtaleCoverMapOver (genericFiberι k Ω toBase)
          (genericFiberMap k E.val.val toBase) (genericFiberMap_genericFiberι k _ toBase) F n y =
            x := by
  rw [smallEtaleFiniteLevelSubgroup, AddSubgroup.mem_iSup_of_directed]
  · simp only [AddMonoidHom.mem_range]
  · refine Monotone.directed_le fun E E' h ↦ ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨(genericFiberι k E.val toBase).smallEtaleCoverMapOver (genericFiberι k E'.val toBase)
      (genericFiberMap k (_root_.IntermediateField.inclusion h) toBase)
      (genericFiberMap_genericFiberι k _ toBase) F n y, ?_⟩
    rw [← smallEtaleCoverMapOver_genericFiberMap_comp]
    simp only [_root_.IntermediateField.val_comp_inclusion h]

/-- **The Galois action preserves the classes coming from a finite level**: for every
`σ ∈ Gal(Ω/k)`, `ρ(σ)` maps `TauCeti.smallEtaleFiniteLevelSubgroup` into itself. -/
theorem smallEtaleGaloisAction_mem_smallEtaleFiniteLevelSubgroup (σ : Ω ≃ₐ[k] Ω) {n : ℕ}
    {x : Sheaf.H (((genericFiberι k Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n}
    (hx : x ∈ smallEtaleFiniteLevelSubgroup k Ω toBase F n) :
    smallEtaleGaloisAction k Ω toBase F n σ x ∈ smallEtaleFiniteLevelSubgroup k Ω toBase F n := by
  obtain ⟨E, y, rfl⟩ := (mem_smallEtaleFiniteLevelSubgroup_iff k Ω toBase F).1 hx
  have := E.property
  let E' : FiniteSubextension k Ω := ⟨E.val.map (σ : Ω →ₐ[k] Ω), inferInstance⟩
  let φ : E.val →ₐ[k] E'.val := E.val.equivMap (σ : Ω →ₐ[k] Ω)
  refine (mem_smallEtaleFiniteLevelSubgroup_iff k Ω toBase F).2 ⟨E',
    (genericFiberι k E.val toBase).smallEtaleCoverMapOver (genericFiberι k E'.val toBase)
      (genericFiberMap k φ toBase) (genericFiberMap_genericFiberι k _ toBase) F n y, ?_⟩
  have hφ : E'.val.val.comp φ = (σ : Ω →ₐ[k] Ω).comp E.val.val :=
    AlgHom.ext fun x ↦ _root_.IntermediateField.coe_equivMap_apply E.val (σ : Ω →ₐ[k] Ω) x
  rw [smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap_eq_comp,
    ← smallEtaleCoverMapOver_genericFiberMap_comp]
  simp only [hφ]

/-- **Classes coming from a finite level have open stabilisers.** For a class `x` of
`Hⁿ(X_Ω, pr⁻¹ F)` pulled back from some `X_E` with `E` finite over `k`, the stabiliser of `x` in
`Gal(Ω/k)` is open for the Krull topology: it is a subgroup containing the open subgroup
`Gal(Ω/E)`. -/
theorem isOpen_smallEtaleGaloisStabilizer {n : ℕ}
    {x : Sheaf.H (((genericFiberι k Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n}
    (hx : x ∈ smallEtaleFiniteLevelSubgroup k Ω toBase F n) :
    IsOpen (smallEtaleGaloisStabilizer k Ω toBase F x : Set (Ω ≃ₐ[k] Ω)) := by
  obtain ⟨E, y, rfl⟩ := (mem_smallEtaleFiniteLevelSubgroup_iff k Ω toBase F).1 hx
  have := E.property
  exact Subgroup.isOpen_mono (fun σ hσ ↦ (mem_smallEtaleGaloisStabilizer_iff k Ω toBase F).2
    (smallEtaleGaloisAction_smallEtaleCoverMapOver_val_of_mem_fixingSubgroup k Ω toBase F hσ y))
    E.val.fixingSubgroup_isOpen

end FiniteLevel

section AbsoluteGaloisGroup

variable (k : Type u) [Field k] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of k))
variable [∀ E : FiniteSubextension k (SeparableClosure k),
    HasExt.{w} (Sheaf ((genericFiber k E.val toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w}
    (Sheaf ((genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology)
      AddCommGrpCat.{u})]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- **Classes coming from a finite level have open stabilisers in `G_k`.** For a scheme `X` over a
field `k` and a class `x` of `Hⁿ(X_{k^sep}, pr⁻¹ F)` pulled back from `X_E` for some finite
subextension `E` of `k^sep/k`, the stabiliser of `x` for the action of the absolute Galois group
`G_k` is open. -/
theorem isOpen_smallEtaleAbsoluteGaloisStabilizer {n : ℕ}
    {x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n}
    (hx : x ∈ smallEtaleFiniteLevelSubgroup k (SeparableClosure k) toBase F n) :
    IsOpen
      (smallEtaleAbsoluteGaloisStabilizer k toBase F x : Set (Field.absoluteGaloisGroup k)) := by
  rw [smallEtaleAbsoluteGaloisStabilizer_eq_comap]
  exact (isOpen_smallEtaleGaloisStabilizer k (SeparableClosure k) toBase F hx).preimage
    (map_continuous (absoluteGaloisGroupRestrictEquiv k))

end AbsoluteGaloisGroup


end

end TauCeti
