/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Section
public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonspecial
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Functor
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonvanishing

/-!
# Nonspecial line bundles and the Abel map over a Noetherian affine base

Let `f : X ⟶ S` be a proper flat surjective morphism, `R` a Noetherian ring with a morphism
`Spec R ⟶ S`, and `M` a line bundle on `X_R` which is rank-one nonspecial on every residue fibre,
with a global section `s` nonzero on every residue fibre. Then the zero scheme
of `s` is the universal divisor with class `[M]`: for every scheme `T` over `Spec R`, a relative
effective Cartier divisor on `X_T` whose Abel class in `Pic(X_T) / Pic(T)` is the pullback of `[M]`
is the pullback of the zero scheme of `s` (`val_eq_comap_zeroIdealSheaf_of_abelMap_app_eq`). There
is no finiteness hypothesis on `T`, and no section of `f` is used.

If `f` is proper, flat, universally open and geometrically reduced, then over a Noetherian affine
base each point of the rank-one nonspecial locus of a line bundle has an affine open neighborhood
with a section as above (`exists_isOpenImmersion_section_of_mem_rankOneNonspecialLocus`).

This is the chart of the Picard functor by nonspecial line bundles of degree the genus, as in
Milne's construction of the Jacobian. The Jacobian Challenge builds the same chart from the
cohomology of the pushforward and represents it by an open subscheme of the Hilbert scheme.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §4.
* A. Delaval, J. Xu and S. Xu, [Jacobian Challenge: The cohomology chart of the Picard
  functor][CohomologyChart] and [Jacobian Challenge: Representing the Picard cohomology chart by a
  Hilbert open][ChartRepresentability].

[CohomologyChart]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/CohomologyChart.lean
[ChartRepresentability]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/ChartRepresentability.lean
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Chart

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A point of an open subset `O` of the spectrum of a Noetherian ring over `S` lies in the image of
an open immersion into `O` from the spectrum of another Noetherian ring, over `S`, together with the
pullback square of the base change of `f` along it. -/
private theorem exists_isOpenImmersion_forall_mem {R : Type u} [CommRing R] [IsNoetherianRing R]
    (r : Spec (.of R) ⟶ S) {O : (Spec (.of R)).Opens} {t : Spec (.of R)} (ht : t ∈ O) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsNoetherianRing R')
      (r' : Spec (.of R') ⟶ S) (c : Over.mk r' ⟶ Over.mk r),
      IsOpenImmersion c.left ∧ t ∈ Set.range c.left ∧ (∀ p, c.left p ∈ O) ∧
        IsPullback ((Over.pullback f).map c).left (pullback.fst r' f) (pullback.fst r f)
          c.left := by
  obtain ⟨R', j, hj, htj, hjO⟩ := Scheme.exists_affine_mem_range_and_range_subset ht
  have : IsNoetherianRing R' :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion j)
  exact ⟨R', inferInstance, inferInstance, j ≫ r, Over.homMk j, hj, htj, fun p ↦ hjO ⟨p, rfl⟩,
    Over.isPullback_pullback_map_left f _⟩

/-- Near a point of the rank-one nonspecial locus, there is an affine open neighborhood on which
the zeroth fibre cohomology has dimension at most one and the first fibre cohomology vanishes. -/
private theorem exists_isOpenImmersion_forall_lt_two_and_subsingleton [IsProper f] [Flat f]
    {R : Type u} [CommRing R] [IsNoetherianRing R] {r : Spec (.of R) ⟶ S}
    (L : InvertibleSheaf (pullback r f)) {t : Spec (.of R)}
    (ht : t ∈ L.rankOneNonspecialLocus (pullback.fst r f)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsNoetherianRing R')
      (r' : Spec (.of R') ⟶ S) (c : Over.mk r' ⟶ Over.mk r),
      IsOpenImmersion c.left ∧ t ∈ Set.range c.left ∧
        ∀ p, fiberCohomologyFinrank
            ((InvertibleSheaf.pullback ((Over.pullback f).map c).left).obj L).obj
            (pullback.fst r' f) 0 p < 2 ∧
          Subsingleton (Cohomology ((Scheme.Modules.pullback ((pullback.fst r' f).fiberι p)).obj
            ((InvertibleSheaf.pullback ((Over.pullback f).map c).left).obj L).obj) 1) := by
  let _ : (pullback r f).Over (Spec (.of R)) := ⟨pullback.fst r f⟩
  have : IsProper (pullback r f ↘ Spec (.of R)) := inferInstanceAs (IsProper (pullback.fst r f))
  have : Flat (pullback r f ↘ Spec (.of R)) := inferInstanceAs (Flat (pullback.fst r f))
  obtain ⟨O, htO, hO⟩ :=
    L.exists_opens_fiberCohomologyFinrank_lt_two_and_subsingleton_cohomology_one_fiber
      (R := R) ht
  obtain ⟨R', _, _, r', c, hc, htc, hcO, H⟩ := exists_isOpenImmersion_forall_mem f r htO
  exact ⟨R', inferInstance, inferInstance, r', c, hc, htc, fun p ↦
    ⟨(H.fiberCohomologyFinrank_baseChange L.obj 0 p).trans_lt (hO _ (hcO p)).1,
      (H.subsingleton_cohomology_fiber_baseChange_iff L.obj 1 p).mpr (hO _ (hcO p)).2⟩⟩

variable [IsProper f] [Flat f] [UniversallyOpen f] [GeometricallyReduced f]

/-- If the first fibre cohomology of a line bundle vanishes everywhere and its zeroth fibre
cohomology has dimension at most one, then a point of its rank-one nonspecial locus has an affine
open neighborhood over which it has a section nonzero on every residue fibre. -/
private theorem exists_isOpenImmersion_section_of_forall_lt_two_and_subsingleton
    {R : Type u} [CommRing R] [IsNoetherianRing R] {r : Spec (.of R) ⟶ S}
    (L : InvertibleSheaf (pullback r f)) {t : Spec (.of R)}
    (ht : t ∈ L.rankOneNonspecialLocus (pullback.fst r f))
    (hL : ∀ p, fiberCohomologyFinrank L.obj (pullback.fst r f) 0 p < 2 ∧
      Subsingleton (Cohomology
        ((Scheme.Modules.pullback ((pullback.fst r f).fiberι p)).obj L.obj) 1)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsNoetherianRing R')
      (r' : Spec (.of R') ⟶ S) (c : Over.mk r' ⟶ Over.mk r),
      IsOpenImmersion c.left ∧ t ∈ Set.range c.left ∧
        ∃ s : Γ(((InvertibleSheaf.pullback ((Over.pullback f).map c).left).obj L).obj, ⊤),
          ((InvertibleSheaf.pullback ((Over.pullback f).map c).left).obj L).rankOneNonspecialLocus
            (pullback.fst r' f) = Set.univ ∧
          ∀ p, ((pullback.fst r' f).fiberι p).pullbackSections
            ((InvertibleSheaf.pullback ((Over.pullback f).map c).left).obj L).obj ⊤ s ≠ 0 := by
  let _ : (pullback r f).Over (Spec (.of R)) := ⟨pullback.fst r f⟩
  have : IsProper (pullback r f ↘ Spec (.of R)) := inferInstanceAs (IsProper (pullback.fst r f))
  have : Flat (pullback r f ↘ Spec (.of R)) := inferInstanceAs (Flat (pullback.fst r f))
  have ht' := ((InvertibleSheaf.mem_rankOneNonspecialLocus_iff _ _ _).mp ht).1
  obtain ⟨s, hs⟩ :=
    InvertibleSheaf.exists_pullbackSections_fiberι_ne_zero_of_subsingleton_cohomology_one_fiber
      (R := R) (X := pullback r f) (L := L) (fun p ↦ (hL p).2) (p := t) (ht'.symm ▸ one_pos)
  obtain ⟨V, -, htV, hnz⟩ := L.exists_isAffineOpen_forall_pullbackSections_fiberι_ne_zero
    (pullback.fst r f) (pullback.fst r f).isOpenMap hs
  obtain ⟨R', _, _, r', c, hc, htc, hcV, H⟩ := exists_isOpenImmersion_forall_mem f r htV
  refine ⟨R', inferInstance, inferInstance, r', c, hc, htc,
    ((Over.pullback f).map c).left.pullbackSections L.obj ⊤ s, ?_, fun p ↦ ?_⟩
  · refine (InvertibleSheaf.rankOneNonspecialLocus_pullback H L).trans
      (Set.eq_univ_of_forall fun p ↦ ?_)
    rw [Set.mem_preimage, InvertibleSheaf.mem_rankOneNonspecialLocus_iff]
    exact ⟨le_antisymm (Nat.lt_succ_iff.mp (hL _).1)
      (L.fiberCohomologyFinrank_zero_pos_of_ne_zero (hnz _ (hcV p))), (hL _).2⟩
  · exact (L.pullbackSections_fiberι_ne_zero_iff_of_isPullback _ H s p).mpr (hnz _ (hcV p))

/-- Let `f` be proper, flat, universally open and geometrically reduced. Over a Noetherian affine
base, each point of the rank-one nonspecial locus of a line bundle has an affine open neighborhood
over which the line bundle is rank-one nonspecial and has a section nonzero on every residue
fibre. -/
theorem exists_isOpenImmersion_section_of_mem_rankOneNonspecialLocus
    {R : Type u} [CommRing R] [IsNoetherianRing R] {r : Spec (.of R) ⟶ S}
    (L : InvertibleSheaf (pullback r f)) {t : Spec (.of R)}
    (ht : t ∈ L.rankOneNonspecialLocus (pullback.fst r f)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsNoetherianRing R')
      (r' : Spec (.of R') ⟶ S) (c : Over.mk r' ⟶ Over.mk r),
      IsOpenImmersion c.left ∧ t ∈ Set.range c.left ∧
        ∃ (M : InvertibleSheaf (pullback r' f)) (s : Γ(M.obj, ⊤)),
          LineBundleClass.mk M =
            LineBundleClass.pullback ((Over.pullback f).map c).left (LineBundleClass.mk L) ∧
          M.rankOneNonspecialLocus (pullback.fst r' f) = Set.univ ∧
          ∀ p, ((pullback.fst r' f).fiberι p).pullbackSections M.obj ⊤ s ≠ 0 := by
  obtain ⟨R₁, _, _, r₁, c₁, _, ⟨t₁, rfl⟩, h₁⟩ :=
    exists_isOpenImmersion_forall_lt_two_and_subsingleton f L ht
  have ht₁ := (InvertibleSheaf.rankOneNonspecialLocus_pullback
    (Over.isPullback_pullback_map_left f c₁) L).ge ht
  obtain ⟨R₂, _, _, r₂, c₂, _, ⟨t₂, rfl⟩, s, hs⟩ :=
    exists_isOpenImmersion_section_of_forall_lt_two_and_subsingleton f _ ht₁ h₁
  refine ⟨R₂, inferInstance, inferInstance, r₂, c₂ ≫ c₁, ?_, ⟨t₂, ?_⟩, _, s, ?_, hs⟩
  · rw [Over.comp_left]
    infer_instance
  · rw [Over.comp_left, Scheme.Hom.comp_apply]
  · have hcomp : (Over.pullback f).map (c₂ ≫ c₁) =
      (Over.pullback f).map c₂ ≫ (Over.pullback f).map c₁ := Functor.map_comp _ _ _
    rw [hcomp, Over.comp_left, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk,
      LineBundleClass.pullback_mk]

end Chart

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f] [Surjective f]

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {r : Spec (.of R) ⟶ S}
    {M : InvertibleSheaf (pullback r f)}
    (hM : M.rankOneNonspecialLocus (pullback.fst r f) = Set.univ) {s : Γ(M.obj, ⊤)}
    (hs : ∀ p, ((pullback.fst r f).fiberι p).pullbackSections M.obj ⊤ s ≠ 0)
include hM hs

/-- The uniqueness statement over an affine base, for a divisor with ideal exactly the inverse of
the pullback of `M`. -/
private theorem eq_comap_zeroIdealSheaf_of_mk_eq {A : Type u} [CommRing A]
    {a : Spec (.of A) ⟶ S} (b : Over.mk a ⟶ Over.mk r)
    {I : (pullback a f).IdealSheafData} (hI : I.IsRelativeEffectiveCartier (pullback.fst a f))
    (h : LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf =
      (LineBundleClass.pullback ((Over.pullback f).map b).left (LineBundleClass.mk M))⁻¹) :
    I = (M.zeroIdealSheaf s).comap ((Over.pullback f).map b).left := by
  let _ : Algebra R A := (Spec.preimage b.left).hom.toAlgebra
  have hb : Spec.algebraMap R A = b.left := Spec.map_preimage _
  let _ : (pullback r f).Over (Spec (.of R)) := ⟨pullback.fst r f⟩
  let _ : (pullback a f).Over (Spec (.of A)) := ⟨pullback.fst a f⟩
  have : IsProper (pullback r f ↘ Spec (.of R)) := inferInstanceAs (IsProper (pullback.fst r f))
  have : Flat (pullback r f ↘ Spec (.of R)) := inferInstanceAs (Flat (pullback.fst r f))
  let j : pullback a f ⟶ pullback r f := ((Over.pullback f).map b).left
  have H : IsPullback j (pullback a f ↘ Spec (.of A)) (pullback r f ↘ Spec (.of R))
      (Spec.algebraMap R A) := by
    rw [hb]
    exact Over.isPullback_pullback_map_left f b
  rw [LineBundleClass.pullback_mk] at h
  obtain ⟨t, rfl⟩ := InvertibleSheaf.exists_zeroIdealSheaf_eq _ hI.isEffectiveCartier h
  have hne (q : Spec (.of A)) : Nonempty ((pullback.fst a f).fiber q) := by
    obtain ⟨x, hx⟩ := (pullback.fst a f).surjective q
    exact ⟨((pullback.fst a f).fiberHomeo q).symm ⟨x, hx⟩⟩
  have ht (q : Spec (.of A)) :=
    InvertibleSheaf.pullbackSections_fiberι_ne_zero_of_isRelativeEffectiveCartier _ t hI q
  exact (InvertibleSheaf.zeroIdealSheaf_eq_zeroIdealSheaf_pullbackSections (R := R)
    (X := pullback r f) (L := M) hM hs H t
    ht).trans (M.zeroIdealSheaf_pullbackSections j s)

/-- **Uniqueness of divisors in a nonspecial class.** Let `M` be a line bundle on `X_R`, with `R`
Noetherian, which is rank-one nonspecial on every fibre, and `s` a global section of `M` which is
nonzero on every fibre. Every relative effective Cartier divisor on a base change `X_T`, whose
Abel class is the pullback of the class of `M`, is the pullback of the zero scheme of `s`. -/
theorem val_eq_comap_zeroIdealSheaf_of_abelMap_app_eq {T : Over S} (b : T ⟶ Over.mk r)
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T))
    (h : (abelMap f).app (op T) (ULift.up D) = (relativePicardPresheaf f).map b.op
      (QuotientGroup.mk (LineBundleClass.mk M))) :
    D.val = (M.zeroIdealSheaf s).comap ((Over.pullback f).map b).left := by
  have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property
  rw [abelMap_app_apply, relativePicardPresheaf_map_mk, divisorBundleClass_def] at h
  obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp h)
  rw [LineBundleClass.pullbackHom_apply, inv_inv] at hn
  choose V hV htV hnV using fun t : T.left ↦ n.exists_isAffineOpen_pullback_fromSpec_eq_one t
  let T' (t : T.left) : Over S := Over.mk ((hV t).fromSpec ≫ T.hom)
  -- On `T' t` the class `n` from the base vanishes.
  let j (t : T.left) : T' t ⟶ T := Over.homMk (hV t).fromSpec
  refine baseChangeIdealSheaf_ext_of_forall_exists f fun t ↦
    ⟨T' t, j t, inferInstanceAs (IsOpenImmersion (hV t).fromSpec), ?_, ?_⟩
  · simp only [j, Over.homMk_left, (hV t).range_fromSpec]
    exact htV t
  · let u := ((Over.pullback f).map (j t)).left
    have hu : IsPullback u (pullback.fst (T' t).hom f) (pullback.fst T.hom f) (j t).left :=
      Over.isPullback_pullback_map_left f (j t)
    have hD' := hD.comap_of_isPullback hu
    have hcomp : (Over.pullback f).map (j t ≫ b) =
      (Over.pullback f).map (j t) ≫ (Over.pullback f).map b := Functor.map_comp _ _ _
    rw [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, ← hcomp]
    refine eq_comap_zeroIdealSheaf_of_mk_eq f hM hs (j t ≫ b) hD' ?_
    rw [← Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf
      hD.isEffectiveCartier, hcomp, Over.comp_left, ← LineBundleClass.pullback_comp]
    have h1 : LineBundleClass.pullback u (LineBundleClass.pullback (pullback.fst T.hom f) n) =
        1 := by
      rw [LineBundleClass.pullback_comp, hu.w, ← LineBundleClass.pullback_comp]
      exact (congrArg _ (hnV t)).trans (LineBundleClass.pullback_one _)
    rw [hn, LineBundleClass.pullback_mul] at h1
    exact eq_inv_of_mul_eq_one_left h1
end

end

end TauCeti.AlgebraicGeometry
