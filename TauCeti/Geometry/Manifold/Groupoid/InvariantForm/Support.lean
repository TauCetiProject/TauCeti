/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.InvariantForm.Support
public import TauCeti.Geometry.Manifold.Groupoid.InvariantForm.Descent

/-!
# Descent of compact-coarse-support invariant forms along full, essentially surjective functors

On a topological smooth groupoid whose source is a smooth local diffeomorphism and whose target is
smooth, invariant forms with compact coarse topological support form the submodule
`TauCeti.Quiver.compactlySupportedInvariantForms` (defined in
`TauCeti.Geometry.Manifold.Category.InvariantForm.Support`).

Along any full, essentially surjective smooth functor `Φ : C ⥤ D` (with locally diffeomorphic
object map and smooth total-arrow map) into a topological smooth groupoid `D` whose induced map on
isomorphism classes is proper, pullback identifies the compact-coarse-support invariant forms on `D`
and `C` (`CategoryTheory.Functor.compactlySupportedInvariantFormsEquiv`). These hypotheses do not
require `Φ` to reflect isomorphisms or preserve isotropy; in particular, they admit functors that
collapse ineffective isotropy. As an important special case, étale refinements whose induced coarse
map is proper (for instance when `Φ` also reflects isomorphisms, so that the induced map on coarse
quotients is a homeomorphism) induce this equivalence. The equivalence computes pullback along `Φ`,
agrees on underlying smooth forms with ordinary invariant-form descent, commutes with exterior
differentiation and two-sided paired wedge products, and respects identity, composition, and smooth
natural transformations.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Chapter 2.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Sections 2–3.
-/

public noncomputable section

open CategoryTheory Set Topology
open scoped Manifold ContDiff

section Equiv

universe v u

open TauCeti
open TauCeti.Quiver (invariantForms compactlySupportedInvariantForms
  wedgeWith_mem_compactlySupportedInvariantForms_left
  wedgeWith_mem_compactlySupportedInvariantForms_right)

variable {E H A K E' H' A' K' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace K]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [TopologicalSpace K']
  {C D : Type u} [Category.{v} C] [Category.{v} D] [TopologicalSpace C] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
  [ChartedSpace H C] [ChartedSpace K (Quiver.Total C)]
  [ChartedSpace H' D] [ChartedSpace K' (Quiver.Total D)]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ A K}
  {I' : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ A' K'}
  [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)]
  [IsManifold I' ∞ D] [IsManifold J' ∞ (Quiver.Total D)]
  {k : ℕ}

namespace CategoryTheory.Functor

section EtaleEquiv

variable [IsGroupoid D] [TauCeti.IsTopologicalGroupoid D]

/-- Descent of an invariant form along a full, essentially surjective functor (in particular an
étale refinement) transports its coarse support by the induced map on isomorphism classes. -/
theorem coarseTSupport_invariantFormsEquiv_symm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Φ : C ⥤ D) [Φ.Full] [Φ.EssSurj]
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
    (ht' : ContMDiff J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
    (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (hΦ₁ : ContMDiff J J' ∞ Φ.toPrefunctor.mapTotal)
    (α : invariantForms I J hs.contMDiff ht V k) :
    ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm α).val.coarseTSupport =
      isomorphismClasses.map Φ.toCatHom '' α.val.coarseTSupport := by
  let β := (Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm α
  have hpre :
      isomorphismClasses.map Φ.toCatHom ⁻¹' β.val.coarseTSupport = α.val.coarseTSupport := by
    rw [← Φ.coarseTSupport_mpullback_eq_preimage_of_mem_invariantForms hs'.isOpenMap
        (fun a ↦ (hs'.isInvertible_mfderiv (by simp) a).surjective) hΦ.contMDiff hΦ.isOpenMap
        (fun x ↦ (hΦ.isInvertible_mfderiv (by simp) x).surjective) β.property,
      Φ.mpullback_invariantFormsEquiv_symm hs ht hs' ht' hΦ hΦ₁ α]
  exact hpre ▸ (Φ.isomorphismClasses_map_surjective.image_preimage _).symm

section EquivAPI

variable (Φ : C ⥤ D) [Φ.Full] [Φ.EssSurj]
  (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
  (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
  (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
  (ht' : ContMDiff J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
  (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (hΦ₁ : ContMDiff J J' ∞ Φ.toPrefunctor.mapTotal)
  (hp : IsProperMap (X := _root_.Quotient (isIsomorphicSetoid C))
    (Y := _root_.Quotient (isIsomorphicSetoid D)) (isomorphismClasses.map Φ.toCatHom))

section SingleCoeff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

include hp in
private theorem map_compactlySupportedInvariantForms_submoduleOf :
    ((compactlySupportedInvariantForms I' J' hs'.contMDiff ht' V k).submoduleOf
        (invariantForms I' J' hs'.contMDiff ht' V k)).map
      (Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁ (V := V) (k := k)).toLinearMap =
      (compactlySupportedInvariantForms I J hs.contMDiff ht V k).submoduleOf
        (invariantForms I J hs.contMDiff ht V k) := by
  ext α
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    simpa only [invariantFormsEquiv_apply, Prefunctor.coe_invariantFormsPullback,
      funext (Functor.toPrefunctor_obj Φ)] using
      Φ.mpullback_mem_compactlySupportedInvariantForms hΦ.contMDiff hΦ₁ hp hφ
  · intro hα
    let β := (Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm α
    have hβc : IsCompact β.val.coarseTSupport := by
      dsimp only [β]
      rw [Φ.coarseTSupport_invariantFormsEquiv_symm hs ht hs' ht' hΦ hΦ₁]
      exact (Quiver.mem_compactlySupportedInvariantForms_iff.mp hα).2.image
        (Φ.continuous_isomorphismClasses_map hΦ.contMDiff.continuous)
    exact ⟨β, Quiver.mem_compactlySupportedInvariantForms_iff.mpr ⟨β.property, hβc⟩,
      (Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).apply_symm_apply α⟩

/-- **Descent of compact-coarse-support invariant forms.** A full, essentially surjective smooth
functor (in particular an étale refinement) with locally diffeomorphic object map, smooth
total-arrow map, and proper induced coarse map into a topological smooth groupoid induces a linear
equivalence on invariant forms with compact coarse support. -/
def compactlySupportedInvariantFormsEquiv :
    compactlySupportedInvariantForms I' J' hs'.contMDiff ht' V k ≃ₗ[ℝ]
      compactlySupportedInvariantForms I J hs.contMDiff ht V k :=
  ((Submodule.submoduleOfEquivOfLe
      (Quiver.compactlySupportedInvariantForms_le_invariantForms
        (hs := hs'.contMDiff) (ht := ht'))).symm.trans
    ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).ofSubmodules _ _
      (Φ.map_compactlySupportedInvariantForms_submoduleOf hs ht hs' ht' hΦ hΦ₁ hp))).trans
  (Submodule.submoduleOfEquivOfLe
    (Quiver.compactlySupportedInvariantForms_le_invariantForms (hs := hs.contMDiff) (ht := ht)))

/-- Applying `compactlySupportedInvariantFormsEquiv` computes pullback along `Φ`. -/
@[simp]
theorem compactlySupportedInvariantFormsEquiv_apply
    (φ : compactlySupportedInvariantForms I' J' hs'.contMDiff ht' V k) :
    Φ.compactlySupportedInvariantFormsEquiv hs ht hs' ht' hΦ hΦ₁ hp φ =
      Φ.compactlySupportedInvariantFormsPullback hΦ.contMDiff hΦ₁ hp φ := by
  apply Subtype.ext
  have h :
      (((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).ofSubmodules _ _
          (Φ.map_compactlySupportedInvariantForms_submoduleOf hs ht hs' ht' hΦ hΦ₁ hp)
          ((Submodule.submoduleOfEquivOfLe
            (Quiver.compactlySupportedInvariantForms_le_invariantForms
              (hs := hs'.contMDiff) (ht := ht'))).symm φ)).val :
          invariantForms I J hs.contMDiff ht V k) =
        Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁
          ⟨φ.val, Quiver.compactlySupportedInvariantForms_le_invariantForms φ.property⟩ :=
    LinearEquiv.ofSubmodules_apply _ _ _
  rw [coe_compactlySupportedInvariantFormsPullback]
  exact (congrArg Subtype.val h).trans (by
    rw [invariantFormsEquiv_apply, Prefunctor.coe_invariantFormsPullback]
    simp only [funext (Functor.toPrefunctor_obj Φ)])

/-- The descended compact-coarse-support form has the same underlying smooth form as ordinary
invariant-form descent. -/
@[simp]
theorem coe_compactlySupportedInvariantFormsEquiv_symm
    (α : compactlySupportedInvariantForms I J hs.contMDiff ht V k) :
    ((Φ.compactlySupportedInvariantFormsEquiv hs ht hs' ht' hΦ hΦ₁ hp).symm α :
        SmoothForm I' D V k) =
      ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm
        ⟨α.val, (Quiver.mem_compactlySupportedInvariantForms_iff.mp α.property).1⟩).val := by
  have h :
      (((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).ofSubmodules _ _
          (Φ.map_compactlySupportedInvariantForms_submoduleOf
            hs ht hs' ht' hΦ hΦ₁ hp)).symm
          ((Submodule.submoduleOfEquivOfLe
            (Quiver.compactlySupportedInvariantForms_le_invariantForms
              (hs := hs.contMDiff) (ht := ht))).symm α) :
          invariantForms I' J' hs'.contMDiff ht' V k) =
        (Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm
          ⟨α.val, (Quiver.mem_compactlySupportedInvariantForms_iff.mp α.property).1⟩ :=
    LinearEquiv.ofSubmodules_symm_apply _ _ _
  exact congrArg Subtype.val h

/-- Descent of compact-coarse-support invariant forms commutes with exterior differentiation. -/
theorem compactlySupportedInvariantFormsEquiv_symm_mextDerivₗ
    (α : compactlySupportedInvariantForms I J hs.contMDiff ht V k) :
    (Φ.compactlySupportedInvariantFormsEquiv hs ht hs' ht' hΦ hΦ₁ hp).symm
        (compactlySupportedInvariantForms.mextDerivₗ I J hs.contMDiff ht V k α) =
      compactlySupportedInvariantForms.mextDerivₗ I' J' hs'.contMDiff ht' V k
        ((Φ.compactlySupportedInvariantFormsEquiv hs ht hs' ht' hΦ hΦ₁ hp).symm α) := by
  rw [LinearEquiv.symm_apply_eq, compactlySupportedInvariantFormsEquiv_apply,
    ← Φ.mextDerivₗ_compactlySupportedInvariantFormsPullback hΦ.contMDiff hΦ₁ hp,
    ← Φ.compactlySupportedInvariantFormsEquiv_apply hs ht hs' ht' hΦ hΦ₁ hp,
    LinearEquiv.apply_symm_apply]

end SingleCoeff

section Wedge

variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] {l : ℕ}
  (μ : V₁ →L[ℝ] V₂ →L[ℝ] V₃)

/-- Descent commutes with pairing a compact-coarse-support form on the left with any invariant form
on the right. -/
theorem compactlySupportedInvariantFormsEquiv_symm_wedgeWith_left
    (α : compactlySupportedInvariantForms I J hs.contMDiff ht V₁ k)
    (β : invariantForms I J hs.contMDiff ht V₂ l) :
    (((Φ.compactlySupportedInvariantFormsEquiv (V := V₃) (k := k + l)
          hs ht hs' ht' hΦ hΦ₁ hp).symm
        ⟨SmoothForm.wedgeWith μ α.val β.val,
          wedgeWith_mem_compactlySupportedInvariantForms_left μ α.property β.property⟩).val :
        SmoothForm I' D V₃ (k + l)) =
      SmoothForm.wedgeWith μ
        ((Φ.compactlySupportedInvariantFormsEquiv hs ht hs' ht' hΦ hΦ₁ hp).symm α).val
        ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm β).val := by
  rw [coe_compactlySupportedInvariantFormsEquiv_symm,
    coe_compactlySupportedInvariantFormsEquiv_symm]
  exact Φ.invariantFormsEquiv_symm_wedgeWith hs ht hs' ht' hΦ hΦ₁ μ
    ⟨α.val, (Quiver.mem_compactlySupportedInvariantForms_iff.mp α.property).1⟩ β

/-- Descent commutes with pairing any invariant form on the left with a compact-coarse-support form
on the right. -/
theorem compactlySupportedInvariantFormsEquiv_symm_wedgeWith_right
    (α : invariantForms I J hs.contMDiff ht V₁ k)
    (β : compactlySupportedInvariantForms I J hs.contMDiff ht V₂ l) :
    (((Φ.compactlySupportedInvariantFormsEquiv (V := V₃) (k := k + l)
          hs ht hs' ht' hΦ hΦ₁ hp).symm
        ⟨SmoothForm.wedgeWith μ α.val β.val,
          wedgeWith_mem_compactlySupportedInvariantForms_right μ α.property β.property⟩).val :
        SmoothForm I' D V₃ (k + l)) =
      SmoothForm.wedgeWith μ ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm α).val
        ((Φ.compactlySupportedInvariantFormsEquiv hs ht hs' ht' hΦ hΦ₁ hp).symm β).val := by
  rw [coe_compactlySupportedInvariantFormsEquiv_symm,
    coe_compactlySupportedInvariantFormsEquiv_symm]
  exact Φ.invariantFormsEquiv_symm_wedgeWith hs ht hs' ht' hΦ hΦ₁ μ α
    ⟨β.val, (Quiver.mem_compactlySupportedInvariantForms_iff.mp β.property).1⟩

end Wedge

end EquivAPI

/-- The identity functor induces the identity equivalence on compact-coarse-support invariant
forms. -/
@[simp]
theorem compactlySupportedInvariantFormsEquiv_id {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [IsGroupoid C] [TauCeti.IsTopologicalGroupoid C]
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (h : IsLocalDiffeomorph I I ∞ (𝟭 C).obj)
    (h₁ : ContMDiff J J ∞ (𝟭 C).toPrefunctor.mapTotal) :
    (𝟭 C).compactlySupportedInvariantFormsEquiv (V := V) (k := k) hs ht hs ht h h₁
        isProperMap_isomorphismClasses_map_id =
      LinearEquiv.refl ℝ _ :=
  LinearEquiv.ext fun φ ↦ by
    rw [compactlySupportedInvariantFormsEquiv_apply,
      LinearMap.congr_fun compactlySupportedInvariantFormsPullback_id φ]
    rfl

end EtaleEquiv

section Comp

variable {E'' H'' A'' K'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] [NormedAddCommGroup A''] [NormedSpace ℝ A''] [TopologicalSpace K'']
  {B : Type u} [Category.{v} B] [TopologicalSpace B] [TopologicalSpace (Quiver.Total B)]
  [ChartedSpace H'' B] [ChartedSpace K'' (Quiver.Total B)]
  {I'' : ModelWithCorners ℝ E'' H''} {J'' : ModelWithCorners ℝ A'' K''}
  [IsManifold I'' ∞ B] [IsManifold J'' ∞ (Quiver.Total B)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Composing full, essentially surjective functors (in particular étale refinements) with proper
coarse maps reverses composition of their equivalences on compact-coarse-support invariant
forms. -/
theorem compactlySupportedInvariantFormsEquiv_comp [IsGroupoid D] [TauCeti.IsTopologicalGroupoid D]
    [IsGroupoid B] [TauCeti.IsTopologicalGroupoid B] (Φ : C ⥤ D) (Ψ : D ⥤ B)
    [Φ.Full] [Φ.EssSurj] [Ψ.Full] [Ψ.EssSurj]
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
    (ht' : ContMDiff J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
    (hs'' : IsLocalDiffeomorph J'' I'' ∞ (Quiver.Total.left : Quiver.Total B → B))
    (ht'' : ContMDiff J'' I'' ∞ (Quiver.Total.right : Quiver.Total B → B))
    (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (hΦ₁ : ContMDiff J J' ∞ Φ.toPrefunctor.mapTotal)
    (hΨ : IsLocalDiffeomorph I' I'' ∞ Ψ.obj) (hΨ₁ : ContMDiff J' J'' ∞ Ψ.toPrefunctor.mapTotal)
    (hpΦ : IsProperMap (X := _root_.Quotient (isIsomorphicSetoid C))
      (Y := _root_.Quotient (isIsomorphicSetoid D)) (isomorphismClasses.map Φ.toCatHom))
    (hpΨ : IsProperMap (X := _root_.Quotient (isIsomorphicSetoid D))
      (Y := _root_.Quotient (isIsomorphicSetoid B)) (isomorphismClasses.map Ψ.toCatHom)) :
    (Φ ⋙ Ψ).compactlySupportedInvariantFormsEquiv (V := V) (k := k) hs ht hs'' ht''
        (fun x ↦ (hΦ x).comp I'' B (hΨ (Φ.obj x)))
        (Prefunctor.mapTotal_comp Φ.toPrefunctor Ψ.toPrefunctor ▸ hΨ₁.comp hΦ₁)
        (isProperMap_isomorphismClasses_map_comp Φ Ψ hpΦ hpΨ) =
      (Ψ.compactlySupportedInvariantFormsEquiv hs' ht' hs'' ht'' hΨ hΨ₁ hpΨ).trans
        (Φ.compactlySupportedInvariantFormsEquiv hs ht hs' ht' hΦ hΦ₁ hpΦ) :=
  LinearEquiv.ext fun φ ↦
    ((Φ ⋙ Ψ).compactlySupportedInvariantFormsEquiv_apply hs ht hs'' ht'' _ _ _ φ).trans <| by
      simp only [LinearEquiv.trans_apply, compactlySupportedInvariantFormsEquiv_apply]
      exact LinearMap.congr_fun
        (compactlySupportedInvariantFormsPullback_comp Φ Ψ
          hΦ.contMDiff hΦ₁ hΨ.contMDiff hΨ₁ hpΦ hpΨ) φ

end Comp

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ Ψ : C ⥤ D}

/-- Smoothly naturally related full, essentially surjective functors (in particular étale
refinements) with proper coarse maps induce the same equivalence on compact-coarse-support invariant
forms. -/
theorem compactlySupportedInvariantFormsEquiv_eq [IsGroupoid D] [TauCeti.IsTopologicalGroupoid D]
    [Φ.Full] [Φ.EssSurj] [Ψ.Full] [Ψ.EssSurj] (η : Φ ⟶ Ψ)
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
    (ht' : ContMDiff J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
    (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (hΨ : IsLocalDiffeomorph I I' ∞ Ψ.obj)
    (hΦ₁ : ContMDiff J J' ∞ Φ.toPrefunctor.mapTotal)
    (hΨ₁ : ContMDiff J J' ∞ Ψ.toPrefunctor.mapTotal)
    (hpΦ : IsProperMap (X := _root_.Quotient (isIsomorphicSetoid C))
      (Y := _root_.Quotient (isIsomorphicSetoid D)) (isomorphismClasses.map Φ.toCatHom))
    (hpΨ : IsProperMap (X := _root_.Quotient (isIsomorphicSetoid C))
      (Y := _root_.Quotient (isIsomorphicSetoid D)) (isomorphismClasses.map Ψ.toCatHom))
    (hη : ContMDiff I J' ∞ fun x ↦ (⟨Φ.obj x, Ψ.obj x, η.app x⟩ : Quiver.Total D)) :
    Φ.compactlySupportedInvariantFormsEquiv (V := V) (k := k) hs ht hs' ht' hΦ hΦ₁ hpΦ =
      Ψ.compactlySupportedInvariantFormsEquiv hs ht hs' ht' hΨ hΨ₁ hpΨ :=
  LinearEquiv.ext fun φ ↦ by
    simp only [Functor.compactlySupportedInvariantFormsEquiv_apply]
    exact LinearMap.congr_fun
      (η.compactlySupportedInvariantFormsPullback_eq
        hΦ.contMDiff hΨ.contMDiff hΦ₁ hΨ₁ hpΦ hpΨ hη) φ

end CategoryTheory.NatTrans

end Equiv
