/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Cohomology.Proper.ClosedFiber
import TauCeti.AlgebraicGeometry.Descent.Ample
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal

/-!
# The ample locus of a line bundle on a proper family

Let `f : X ⟶ S` be proper and of finite presentation, and let `a` be a line-bundle class on `X`.
The points `s` of `S` for which the restriction of `a` to the fibre `X_s` is ample form an open
subset of `S`, the *ample locus* `TauCeti.AlgebraicGeometry.LineBundleClass.ampleLocus f a`. It is
the largest open of `S` over which `a` is relatively ample
(`TauCeti.AlgebraicGeometry.LineBundleClass.le_ampleLocus_iff`), and its formation commutes with
base change (`TauCeti.AlgebraicGeometry.LineBundleClass.ampleLocus_of_isPullback`). In particular
`a` is relatively ample as soon as it is ample on every fibre
(`TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_forall_isAmple_pullback_fiberι`).
The morphism `f` is not assumed flat, and `S` is arbitrary.

If `S` is locally Noetherian, ampleness on the fibre `X_s` implies ampleness over
`Spec 𝒪_{S,s}` by the closed fibre criterion
`AlgebraicGeometry.Scheme.Hom.isAmple_pullback_iff_of_le_jacobson`, and ampleness
spreads out from `Spec 𝒪_{S,s}` to an open neighbourhood of `s`. In general an affine `S` is a
cofiltered limit of Noetherian affine schemes, and both `f` and `a` come from some stage. Ampleness
on the fibre descends to the corresponding fibre at that stage, because the extension of residue
fields is faithfully flat.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.ampleLocus f a`: the open subset of `S` over which
  `a` is ample on the fibres of `f`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.isOpen_setOf_isAmple_pullback_fiberι`: ampleness on
  the fibres is an open condition on the base.
* `TauCeti.AlgebraicGeometry.LineBundleClass.le_ampleLocus_iff`: an open `U` lies in the ample
  locus exactly when `a` is relatively ample over `U`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_forall_isAmple_pullback_fiberι`:
  relative ampleness is ampleness on all fibres.
* `TauCeti.AlgebraicGeometry.LineBundleClass.ampleLocus_of_isPullback`: the ample locus commutes
  with base change.

## References

* A. Grothendieck, *EGA III₁*, 4.7.1, for a proper morphism to a locally Noetherian scheme.
* A. Grothendieck, *EGA IV₃*, 9.6.4, for a proper morphism of finite presentation, by reduction to
  a Noetherian base.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X S : Scheme.{u}}

/-- A relatively ample class is ample on every fibre. -/
theorem IsRelativelyAmple.isAmple_pullback_fiberι {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) (s : S) : (LineBundleClass.pullback (f.fiberι s) a).IsAmple :=
  -- The fibre `f.fiber s` is by definition the pullback of `f` along `Spec κ(s) ⟶ S`.
  (h.of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField s))).isAmple

/-- **Ampleness on fibres is insensitive to base change.** Let `f' : X' ⟶ S'` be the base change of
`f : X ⟶ S` along `g : S' ⟶ S`. For a point `s'` of `S'`, a line-bundle class on `X` is ample on the
fibre of `f` over `g s'` exactly when its pullback to `X'` is ample on the fibre of `f'` over
`s'`. -/
theorem isAmple_pullback_fiberι_iff_of_isPullback {X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {g : S' ⟶ S} {g' : X' ⟶ X} (H : IsPullback g' f' f g) (a : LineBundleClass X) (s' : S') :
    (pullback (f'.fiberι s') (pullback g' a)).IsAmple ↔
      (pullback (f.fiberι (g s')) a).IsAmple := by
  let _ : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  have hfib := H.isPullback_fiberBaseChangeMap s'
  have : IsAffineHom (H.toCommSq.fiberBaseChangeMap s') :=
    MorphismProperty.of_isPullback hfib.flip inferInstance
  rw [pullback_comp, ← H.toCommSq.fiberBaseChangeMap_comp_fiberι s', ← pullback_comp]
  exact ⟨fun h ↦ IsAmple.of_isPullback_of_faithfullyFlat (R := S.residueField (g s'))
    (S := S'.residueField s') hfib h, fun h ↦ h.pullback _⟩

/-- A class on a proper scheme over a Noetherian local ring is ample if it is ample on the closed
fibre. -/
private theorem isAmple_of_isAmple_pullback_closedFiber {R : CommRingCat.{u}} [IsNoetherianRing R]
    [IsLocalRing R] {Y Y₀ : Scheme.{u}} {f : Y ⟶ Spec R} [IsProper f] {i : Y₀ ⟶ Y}
    {f₀ : Y₀ ⟶ Spec (.of (IsLocalRing.ResidueField R))} {a : LineBundleClass Y}
    (H : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (ha : (pullback i a).IsAmple) : a.IsAmple :=
  (Scheme.Hom.isAmple_pullback_iff_of_le_jacobson (R := R) f
    (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge H).mp ha

/-- Over a locally Noetherian base, a class ample on the fibre over `s` is ample over an affine
open neighbourhood of `s`. -/
private theorem exists_isAffineOpen_isAmple_pullback_ι_of_isLocallyNoetherian
    [IsLocallyNoetherian S] (f : X ⟶ S) [IsProper f] {a : LineBundleClass X} {s : S}
    (ha : (pullback (f.fiberι s) a).IsAmple) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ (pullback (f ⁻¹ᵁ U).ι a).IsAmple := by
  refine f.exists_isAffineOpen_isAmple_pullback_ι s ?_
  let q : Spec (S.residueField s) ⟶ Spec (S.presheaf.stalk s) := Spec.map (S.residue s)
  -- The fibre over `s` is the closed fibre of the base change to `Spec 𝒪_{S,s}`.
  have hfib : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (q ≫ S.fromSpecStalk s) :=
    IsPullback.of_hasPullback f (S.fromSpecResidueField s)
  have H := IsPullback.of_right' hfib (IsPullback.of_hasPullback f (S.fromSpecStalk s))
  refine isAmple_of_isAmple_pullback_closedFiber H ?_
  rwa [pullback_comp, IsPullback.lift_fst]

/-- A proper family of finite presentation over an affine scheme, with a line-bundle class on its
source, is the base change of a proper family over a Noetherian affine scheme, and the class is
pulled back from the source of that family. -/
private theorem exists_isPullback_isNoetherian_of_isAffine [IsAffine S] (f : X ⟶ S) [IsProper f]
    [LocallyOfFinitePresentation f] (a : LineBundleClass X) :
    ∃ (T Y : Scheme.{u}) (_ : IsAffine T) (_ : IsNoetherian T) (g : Y ⟶ T) (_ : IsProper g)
      (h : X ⟶ Y) (q : S ⟶ T) (b : LineBundleClass Y), IsPullback h f g q ∧ pullback h b = a := by
  -- Write `S` as a limit of Noetherian affine schemes, and descend `f` to a stage `i`.
  obtain ⟨J, _, _, D, π, ⟨hc⟩, htrans, hstage⟩ := S.exists_isLimit_noetherian_of_isAffine
  have {i j : J} (t : i ⟶ j) : IsAffineHom (D.map t) := htrans t
  have (j : J) : IsAffine (D.obj j) := (hstage j).1
  have (j : J) : IsNoetherian (D.obj j) := (hstage j).2.1
  obtain ⟨i₀⟩ : Nonempty J := IsCofiltered.nonempty
  obtain ⟨i, X₀, f₀, _, _, p, H₀⟩ := hc.exists_isPullback_of_isProper i₀ f
  -- Descend the class to the base change of `X₀` to a later stage `j`.
  let e : X ≅ (Limits.pullback (π.app i) f₀) := H₀.flip.isoPullback
  have hcD := hc.pullbackOver f₀
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f₀
  have : QuasiSeparatedSpace X₀ := quasiSeparatedSpace_of_quasiSeparated f₀
  have : IsAffineHom (Limits.pullback.snd (D.map (𝟙 i)) f₀) := inferInstance
  have : CompactSpace ((D.pullbackOver f₀).obj (Over.mk (𝟙 i))) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd (D.map (𝟙 i)) f₀)
  have : QuasiSeparatedSpace ((D.pullbackOver f₀).obj (Over.mk (𝟙 i))) :=
    quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.snd (D.map (𝟙 i)) f₀)
  obtain ⟨j, b, hb⟩ := hcD.exists_lineBundleClass_pullback_eq (Over.mk (𝟙 i)) (pullback e.inv a)
  let q : S ⟶ D.obj j.left := π.app j.left
  let h : X ⟶ Limits.pullback (D.map j.hom) f₀ :=
    e.hom ≫ ((Cone.mk S π).pullbackOver f₀).π.app j
  refine ⟨D.obj j.left, _, inferInstance, inferInstance, Limits.pullback.fst (D.map j.hom) f₀,
    inferInstance, h, q, b, ?_, ?_⟩
  · refine IsPullback.of_right (h₁₂ := Limits.pullback.snd (D.map j.hom) f₀) (v₁₃ := f₀)
      (h₂₂ := D.map j.hom) ?_ ?_ (IsPullback.of_hasPullback _ _).flip
    · have hp : h ≫ Limits.pullback.snd (D.map j.hom) f₀ = p := by
        simp only [h, e, Category.assoc, Limits.pullback.lift_snd, Category.comp_id]
        exact H₀.flip.isoPullback_hom_snd
      have hq : q ≫ D.map j.hom = π.app i := (Cone.mk S π).w j.hom
      rwa [hp, hq]
    · simp only [h, e, q, Category.assoc, Limits.pullback.lift_fst]
      exact H₀.flip.isoPullback_hom_fst_assoc _
  · rw [← pullback_comp, hb, pullback_comp, Iso.hom_inv_id, pullback_id]

/-- Over an affine base, a class ample on the fibre over `s` is ample over an affine open
neighbourhood of `s`. -/
private theorem exists_isAffineOpen_isAmple_pullback_ι_of_isAffine [IsAffine S] (f : X ⟶ S)
    [IsProper f] [LocallyOfFinitePresentation f] {a : LineBundleClass X} {s : S}
    (ha : (pullback (f.fiberι s) a).IsAmple) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ (pullback (f ⁻¹ᵁ U).ι a).IsAmple := by
  obtain ⟨T, Y, _, _, g, _, h, q, b, H, rfl⟩ := exists_isPullback_isNoetherian_of_isAffine f a
  -- Apply the Noetherian case over `T`, and pull back.
  obtain ⟨U, hU, hsU, hUb⟩ := exists_isAffineOpen_isAmple_pullback_ι_of_isLocallyNoetherian g
    ((isAmple_pullback_fiberι_iff_of_isPullback H b s).mp ha)
  have : IsAffineHom h := MorphismProperty.of_isPullback H.flip inferInstance
  have hopen : h ⁻¹ᵁ g ⁻¹ᵁ U = f ⁻¹ᵁ q ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
  refine ⟨q ⁻¹ᵁ U, hU.preimage q, hsU, ?_⟩
  have : IsAffineHom (h ∣_ g ⁻¹ᵁ U) := IsZariskiLocalAtTarget.restrict ‹IsAffineHom h› _
  rw [← hopen, pullback_comp, ← morphismRestrict_ι, ← pullback_comp]
  exact hUb.pullback _

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- **Ampleness on a fibre spreads out.** Let `f : X ⟶ S` be proper and of finite presentation. If a
line-bundle class on `X` is ample on the fibre over `s`, then its restriction to `f⁻¹ U` is ample
for some affine open neighbourhood `U` of `s`. -/
theorem exists_isAffineOpen_isAmple_pullback_ι_of_isAmple_pullback_fiberι (f : X ⟶ S)
    [IsProper f] [LocallyOfFinitePresentation f] {a : LineBundleClass X} {s : S}
    (ha : (LineBundleClass.pullback (f.fiberι s) a).IsAmple) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a).IsAmple := by
  obtain ⟨A, hA, hsA, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top s)
  have : IsAffine A.toScheme := hA
  obtain ⟨V, hV, hsV, h⟩ := LineBundleClass.exists_isAffineOpen_isAmple_pullback_ι_of_isAffine
    (f ∣_ A) (s := ⟨s, hsA⟩)
    ((LineBundleClass.isAmple_pullback_fiberι_iff_of_isPullback
      (isPullback_morphismRestrict f A).flip a _).mpr ha)
  refine ⟨A.ι ''ᵁ V, hV.image_of_isOpenImmersion A.ι, ⟨⟨s, hsA⟩, hsV, rfl⟩, ?_⟩
  rwa [LineBundleClass.isAmple_pullback_ι_pullback_ι_iff, image_morphismRestrict_preimage] at h

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X S : Scheme.{u}}

/-- **Ampleness on the fibres is an open condition.** Let `f : X ⟶ S` be proper and of finite
presentation, and let `a` be a line-bundle class on `X`. The points `s` of `S` such that `a` is
ample on the fibre `X_s` form an open subset of `S`. -/
theorem isOpen_setOf_isAmple_pullback_fiberι (f : X ⟶ S) [IsProper f]
    [LocallyOfFinitePresentation f] (a : LineBundleClass X) :
    IsOpen {s : S | (pullback (f.fiberι s) a).IsAmple} := by
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
  obtain ⟨U, hU, hsU, h⟩ := f.exists_isAffineOpen_isAmple_pullback_ι_of_isAmple_pullback_fiberι hs
  have : IsAffine U.toScheme := hU
  refine ⟨U, fun t ht ↦ ?_, U.isOpen, hsU⟩
  exact (isAmple_pullback_fiberι_iff_of_isPullback (isPullback_morphismRestrict f U).flip a
    ⟨t, ht⟩).mp (((isRelativelyAmple_iff_isAmple _ _).mpr h).isAmple_pullback_fiberι _)

variable (f : X ⟶ S) [IsProper f] [LocallyOfFinitePresentation f] (a : LineBundleClass X)

/-- The **ample locus** of a line-bundle class `a` on a proper family `f : X ⟶ S` of finite
presentation: the open subset of the points `s` of `S` such that `a` is ample on the fibre `X_s`. -/
def ampleLocus : S.Opens :=
  ⟨{s : S | (pullback (f.fiberι s) a).IsAmple}, isOpen_setOf_isAmple_pullback_fiberι f a⟩

variable {f a}

/-- A point lies in the ample locus exactly when the class is ample on the fibre over it. -/
@[simp]
theorem mem_ampleLocus {s : S} : s ∈ ampleLocus f a ↔ (pullback (f.fiberι s) a).IsAmple :=
  Iff.rfl

/-- **Relative ampleness is ampleness on the fibres.** On a proper family of finite presentation,
a line-bundle class is relatively ample exactly when it is ample on every fibre. -/
theorem isRelativelyAmple_iff_forall_isAmple_pullback_fiberι :
    a.IsRelativelyAmple f ↔ ∀ s : S, (pullback (f.fiberι s) a).IsAmple := by
  refine ⟨fun h ↦ h.isAmple_pullback_fiberι, fun h ↦ ?_⟩
  choose U hU hsU ha using fun s ↦
    f.exists_isAffineOpen_isAmple_pullback_ι_of_isAmple_pullback_fiberι (h s)
  exact (isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen U
    (top_unique fun s _ ↦ Opens.mem_iSup.mpr ⟨s, hsU s⟩) hU).mpr ha

/-- The ample locus is everything exactly when the class is relatively ample. -/
@[simp]
theorem ampleLocus_eq_top_iff : ampleLocus f a = ⊤ ↔ a.IsRelativelyAmple f := by
  simp only [isRelativelyAmple_iff_forall_isAmple_pullback_fiberι, SetLike.ext_iff,
    mem_ampleLocus, Opens.mem_top, iff_true]

/-- Passing to a positive power does not change the ample locus. -/
theorem ampleLocus_pow {n : ℕ} (hn : 0 < n) : ampleLocus f (a ^ n) = ampleLocus f a := by
  ext s
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_ampleLocus, mem_ampleLocus, pullback_pow,
    isAmple_pow_iff hn]

/-- **The ample locus commutes with base change.** If `f' : X' ⟶ S'` is the base change of `f` along
`g : S' ⟶ S`, then the ample locus of the pullback of `a` to `X'` is the preimage of that of `a`. -/
theorem ampleLocus_of_isPullback {X' S' : Scheme.{u}} {f' : X' ⟶ S'} [IsProper f']
    [LocallyOfFinitePresentation f'] {g : S' ⟶ S} {g' : X' ⟶ X} (H : IsPullback g' f' f g) :
    ampleLocus f' (pullback g' a) = g ⁻¹ᵁ ampleLocus f a :=
  Opens.ext <| Set.ext fun s' ↦ isAmple_pullback_fiberι_iff_of_isPullback H a s'

/-- **The ample locus is the largest open over which the class is relatively ample.** -/
theorem le_ampleLocus_iff {U : S.Opens} :
    U ≤ ampleLocus f a ↔ (pullback (f ⁻¹ᵁ U).ι a).IsRelativelyAmple (f ∣_ U) := by
  rw [← ampleLocus_eq_top_iff, ampleLocus_of_isPullback (isPullback_morphismRestrict f U).flip]
  -- `U.ι` sends a point `s` of the scheme `U` to `s.val`. The lemma `Scheme.Opens.ι_apply` saying
  -- so is stated for points of the subtype `U` of `S`, not of the carrier of `U.toScheme`, so it
  -- does not rewrite here; both sides are membership of `s.val` by definition.
  have key (s : U.toScheme) : s ∈ U.ι ⁻¹ᵁ ampleLocus f a ↔ s.val ∈ ampleLocus f a := Iff.rfl
  refine ⟨fun h ↦ top_unique fun s _ ↦ (key s).mpr (h s.property), fun h s hs ↦ ?_⟩
  exact (key ⟨s, hs⟩).mp (h ▸ Opens.mem_top _)

/-- A line-bundle class is relatively ample over its ample locus. -/
theorem isRelativelyAmple_morphismRestrict_ampleLocus :
    (pullback (f ⁻¹ᵁ ampleLocus f a).ι a).IsRelativelyAmple (f ∣_ ampleLocus f a) :=
  le_ampleLocus_iff.mp le_rfl

end TauCeti.AlgebraicGeometry.LineBundleClass
