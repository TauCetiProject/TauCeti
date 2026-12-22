/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Seesaw
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Restrict

/-!
# The locus where a line bundle is trivial on the fibres

Let `R` be a Noetherian ring and `X` a scheme proper over `Spec R` whose fibres
`X_p = X ×_R κ(p)` are integral, and let `L` be a line bundle on `X` that is flat over `R`, as
every line bundle is when `X` is flat over `R`. The set of primes `p` of `R` at which the
restriction of `L` to the fibre `X_p` is trivial is closed in `Spec R`
(`TauCeti.AlgebraicGeometry.isClosed_setOf_pullback_mk_eq_one`). This is the first half of the
seesaw theorem.

The proof combines two facts. On an integral scheme proper over a field, a line bundle is
trivial exactly when both it and its dual have a nonzero global section
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField`): the
product of the two sections is a nonzero, hence invertible, constant. So the locus is the
intersection of the loci where `H⁰(X_p, L_p)` and `H⁰(X_p, L_p^∨)` are nonzero, and both are
closed by the semicontinuity theorem
(`TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber`).

For a geometrically integral morphism every fibre is integral, which gives the form
`TauCeti.AlgebraicGeometry.isClosed_setOf_pullback_mk_eq_one_of_geometricallyIntegral`.

Over an arbitrary locally Noetherian base `S`, let `f : X ⟶ S` be proper and flat with
geometrically integral fibres. The set of points `s ∈ S` such that `L` is trivial on the fibre
`X_s` is closed
(`TauCeti.AlgebraicGeometry.LineBundleClass.isClosed_setOf_pullback_fiberι_eq_one`). Since
fibrewise triviality is compatible with restriction to an open subscheme of the base
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_fiberι_pullback_eq_one_iff`), this follows
from the affine case. It is the closedness input in the proof of the theorem of the cube, where
the locus of points `w` of a connected base `W` over which a line bundle on `U × V × W`
restricts trivially is shown to be both closed and open. The fibre `X_s` maps to the local scheme
`X ×_S Spec 𝒪_{S,s}`, so a class trivial over the local scheme is trivial on the fibre
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_fiberι_eq_one_of_pullback_fromSpecStalk`).

The locally Noetherian hypothesis is not needed on the base itself. Let `f' : X' ⟶ S'` be the base
change of `f` along an arbitrary morphism `S' ⟶ S`, for instance the projection `S' ×_K Y ⟶ S'` for
a scheme `Y` proper and geometrically integral over a field `K` and any `K`-scheme `S'`. The
trivial locus on `S'` of a class on `X'` is still closed
(`TauCeti.AlgebraicGeometry.LineBundleClass.isClosed_setOf_pullback_fiberι_eq_one_of_isPullback`):
locally on `S'` the class is pulled back from the base change of `f` to a scheme of finite type
over `S`.

Over a field `K`, closedness combines with the seesaw principle: a line-bundle class on
`S ×_K X`, for `S` reduced and locally Noetherian and `X` proper and geometrically integral with a
rational point `x₀`, that is trivial on the fibres over a dense set of points of `S` and along the
section `s ↦ (s, x₀)` is trivial
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_dense_setOf_pullback_fiberι_eq_one`).

## Main results

* `TauCeti.AlgebraicGeometry.isClosed_setOf_pullback_mk_eq_one`: the trivial locus of a line
  bundle on the fibres of a proper family with integral fibres is closed;
* `TauCeti.AlgebraicGeometry.isClosed_setOf_pullback_mk_eq_one_of_geometricallyIntegral`: the
  same for a geometrically integral family;
* `TauCeti.AlgebraicGeometry.LineBundleClass.isClosed_setOf_pullback_fiberι_eq_one`: the
  trivial locus of a line-bundle class on the fibres of a proper flat morphism with
  geometrically integral fibres over a locally Noetherian scheme is closed;
* `TauCeti.AlgebraicGeometry.LineBundleClass.isClosed_setOf_pullback_fiberι_eq_one_of_isPullback`:
  the same for every base change of such a morphism, over a base that need not be Noetherian;
* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_fiberι_eq_one_of_pullback_fromSpecStalk`:
  a class trivial over the local scheme at `s` is trivial on the fibre at `s`;
* `TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_dense_setOf_pullback_fiberι_eq_one`: over
  a field, a class on `S ×_K X` that is trivial on a dense set of fibres and along a section is
  trivial.

## References

* D. Mumford, *Abelian Varieties*, §5, Corollary 6 (the seesaw theorem).
* J. S. Milne, *Abelian Varieties* (2008), I, §5, the seesaw principle.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **The trivial locus is closed.** Let `R` be a Noetherian ring and `X` a scheme proper over
`Spec R` whose fibres `X_p = X ×_R κ(p)` are integral. For a line bundle `L` on `X` flat over
`R`, the set of primes `p` such that the restriction of `L` to `X_p` is trivial is closed in
`Spec R`. -/
theorem isClosed_setOf_pullback_mk_eq_one [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))]
    (hX : ∀ p : PrimeSpectrum R, IsIntegral (pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))))
    (L : InvertibleSheaf X) (hL : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x)) :
    IsClosed {p : PrimeSpectrum R | LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        (LineBundleClass.mk L) = 1} := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have hdual (x : X) : Module.Flat R ((InvertibleSheaf.dual L).obj.presheaf.stalk x) :=
    have := hL x
    flat_base_stalk_of_isInvertible_of_flat L.obj x _
  -- The loci where `H⁰` of `L` and of its dual are nonzero on the fibre are closed.
  have h₁ := upperSemicontinuous_finrank_cohomology_fiber L.obj hL
    (finite_cohomology_of_isProper R L.obj) 0
  have h₂ := upperSemicontinuous_finrank_cohomology_fiber (InvertibleSheaf.dual L).obj hdual
    (finite_cohomology_of_isProper R _) 0
  convert (UpperSemicontinuous.isClosed_preimage h₁ 1).inter
    (UpperSemicontinuous.isClosed_preimage h₂ 1) using 1
  -- On each fibre, triviality is the nonvanishing of both spaces of sections.
  ext p
  let K := p.asIdeal.ResidueField
  let g := pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  have := hX p
  have : IsProper (pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R K)))
      ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.snd _ _))
  have hK := Scheme.isField_globalSections_of_isReduced_of_connectedSpace
    (pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R K)))) K
  have hinv : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L) *
      LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (InvertibleSheaf.dual L)) = 1 := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mul, ← LineBundleClass.inv_mk, mul_inv_cancel,
      LineBundleClass.pullback_one]
  simp only [Set.mem_ofPred_eq, LineBundleClass.pullback_mk, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_Ici, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero]
  exact (InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField hK hinv).trans
    (and_congr (finrank_cohomology_zero_pos_iff_of_isProper K _).symm
      (finrank_cohomology_zero_pos_iff_of_isProper K _).symm)

/-- **The trivial locus is closed, geometrically integral form.** For a scheme `X` proper and
geometrically integral over the spectrum of a Noetherian ring `R` and a line bundle `L` on `X`
flat over `R`, the set of primes `p` such that the restriction of `L` to the fibre
`X ×_R κ(p)` is trivial is closed in `Spec R`. -/
theorem isClosed_setOf_pullback_mk_eq_one_of_geometricallyIntegral [IsNoetherianRing R]
    [IsProper (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x)) :
    IsClosed {p : PrimeSpectrum R | LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        (LineBundleClass.mk L) = 1} :=
  isClosed_setOf_pullback_mk_eq_one
    (fun _ ↦ GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)) L hL

namespace LineBundleClass

section Affine

variable [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]

/-- Over a Noetherian affine base, the locus of fibres `(X ↘ Spec R).fiberι p` on which a
line-bundle class is trivial is closed: this is
`TauCeti.AlgebraicGeometry.isClosed_setOf_pullback_mk_eq_one_of_geometricallyIntegral`, with the
fibre over `p` identified with the base change along `Spec κ(p) ⟶ Spec R`. -/
private theorem isClosed_setOf_pullback_fiberι_eq_one_of_affine (c : LineBundleClass X) :
    IsClosed {p : Spec (.of R) | pullback ((X ↘ Spec (.of R)).fiberι p) c = 1} := by
  obtain ⟨L, rfl⟩ := mk_surjective c
  let r (p : PrimeSpectrum R) : Spec (.of p.asIdeal.ResidueField) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  -- The points of `Spec (.of R)` are by definition the elements of `PrimeSpectrum R`, and the
  -- closedness result `isClosed_setOf_pullback_mk_eq_one_of_geometricallyIntegral` is stated for
  -- a set of `PrimeSpectrum R`, so both sides are read as sets of prime ideals of `R`.
  suffices hs : {p : Spec (.of R) | pullback ((X ↘ Spec (.of R)).fiberι p) (mk L) = 1} =
      {p : PrimeSpectrum R | pullback (Limits.pullback.fst (X ↘ Spec (.of R)) (r p)) (mk L) = 1} by
    rw [hs]
    exact isClosed_setOf_pullback_mk_eq_one_of_geometricallyIntegral L
      (fun x ↦ L.obj.flat_stalk_over_base R x)
  refine Set.ext fun (p : PrimeSpectrum R) ↦ ?_
  have hp : r p (IsLocalRing.closedPoint _) = p := Spec.map_algebraMap_residueField_closedPoint p
  have key := (mk L).pullback_eq_one_iff_pullback_fiberι_eq_one (X ↘ Spec (.of R))
    (IsPullback.of_hasPullback (X ↘ Spec (.of R)) (r p))
  rw [hp] at key
  exact key.symm

end Affine

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

/-- **The triviality locus is closed.** Let `f : X ⟶ S` be a proper flat morphism with
geometrically integral fibres over a locally Noetherian scheme. For a line-bundle class `c` on `X`,
the set of points `s ∈ S` such that `c` is trivial on the fibre `X_s` is closed. -/
theorem isClosed_setOf_pullback_fiberι_eq_one {X : Scheme.{u}} (c : LineBundleClass X)
    (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyIntegral f] :
    IsClosed {s : S | pullback (f.fiberι s) c = 1} := by
  refine (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top S)).isClosed_iff_coe_preimage
    |>.mpr fun U ↦ ?_
  -- Over the affine open `U ≅ Spec Γ(S, U)`, compare with the affine case through the restriction
  -- of `f` to `f⁻¹ U`, which is the base change of `f` along `Spec Γ(S, U) ≅ U ⊆ S`.
  let e := U.property.isoSpec
  have : IsNoetherianRing Γ(S, U.val) := IsLocallyNoetherian.component_noetherian U
  let := f.preimageOverAffineOpen U.property
  have H : IsPullback (f ⁻¹ᵁ U.val).ι ((f ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val)))
      f U.property.fromSpec := by
    rw [f.preimageOverAffineOpen_over U.property]
    exact IsAffineOpen.isPullback_morphismRestrict_isoSpec f U.property
  have : IsProper ((f ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val))) :=
    f.property_preimageOverAffineOpen U.property @IsProper inferInstance
  have : Flat ((f ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val))) :=
    f.property_preimageOverAffineOpen U.property @Flat inferInstance
  have : GeometricallyIntegral ((f ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val))) := by
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso
      (P := (@GeometricallyIntegral : MorphismProperty Scheme.{u}))
    exact f.property_preimageOverAffineOpen U.property @GeometricallyIntegral inferInstance
  have hA := isClosed_setOf_pullback_fiberι_eq_one_of_affine (R := Γ(S, U.val))
    (pullback (f ⁻¹ᵁ U.val).ι c)
  have hc : IsClosed ((fun x : U.val ↦ e.hom x) ⁻¹' _) := hA.preimage e.hom.continuous
  convert hc using 2
  refine Set.ext fun x ↦ ?_
  -- View `x` as a point of the scheme `U`, on which `e` is defined.
  let y : U.val.toScheme := x
  have key := c.pullback_fiberι_pullback_eq_one_iff f H (e.hom y)
  rw [← Scheme.Hom.comp_apply, U.property.isoSpec_hom_fromSpec] at key
  exact key.symm

/-- Closedness of the triviality locus over a base affine over a Noetherian scheme `S`: the class
comes from a base of finite type over `S`, which is again Noetherian. -/
private theorem isClosed_setOf_pullback_fiberι_eq_one_of_isAffineHom {X S S' : Scheme.{u}}
    [IsLocallyNoetherian S] [CompactSpace S] (f : X ⟶ S) [IsProper f] [Flat f]
    [GeometricallyIntegral f] (g : S' ⟶ S) [IsAffineHom g]
    (c : LineBundleClass (Limits.pullback g f)) :
    IsClosed {s : S' | pullback ((Limits.pullback.fst g f).fiberι s) c = 1} := by
  obtain ⟨T, _, _, a, b, rfl⟩ := exists_lineBundleClass_pullback_finiteType f g c
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  have H : IsPullback ((Over.pullback f).map a).left (Limits.pullback.fst g f)
      (Limits.pullback.fst T.hom f) a.left := by
    refine .of_right (h₁₂ := Limits.pullback.snd T.hom f) (v₁₃ := f) (h₂₂ := T.hom) ?_ ?_
      (IsPullback.of_hasPullback T.hom f).flip
    · simpa using (IsPullback.of_hasPullback g f).flip
    · simp
  -- The triviality locus is the preimage of the one of `b` on the Noetherian scheme `T`.
  have hset : {s : S' | pullback ((Limits.pullback.fst g f).fiberι s)
      (pullback ((Over.pullback f).map a).left b) = 1} =
      a.left ⁻¹' {t | pullback ((Limits.pullback.fst T.hom f).fiberι t) b = 1} :=
    Set.ext fun s ↦ b.pullback_fiberι_pullback_eq_one_iff _ H s
  rw [hset]
  exact (isClosed_setOf_pullback_fiberι_eq_one b _).preimage a.left.continuous

/-- **The triviality locus is closed over a base that need not be Noetherian.** Let `f' : X' ⟶ S'`
be the base change, along an arbitrary `g : S' ⟶ S`, of a proper flat morphism `f : X ⟶ S` with
geometrically integral fibres over a locally Noetherian scheme. For a line-bundle class `c` on
`X'`, the set of points `s ∈ S'` such that `c` is trivial on the fibre `X'_s` is closed. -/
theorem isClosed_setOf_pullback_fiberι_eq_one_of_isPullback {X S X' S' : Scheme.{u}}
    [IsLocallyNoetherian S] {f : X ⟶ S} [IsProper f] [Flat f] [GeometricallyIntegral f]
    {g : S' ⟶ S} {i : X' ⟶ X} {f' : X' ⟶ S'} (H : IsPullback i f' f g) (c : LineBundleClass X') :
    IsClosed {s : S' | pullback (f'.fiberι s) c = 1} := by
  have : IsProper f' := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral f' := MorphismProperty.of_isPullback H ‹_›
  -- Cover `S'` by affine opens `V` mapping to affine opens `U` of `S`.
  choose U hU hsU using fun s : S' ↦ exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (g s))
  choose V hV hsV hVU using fun s : S' ↦ exists_isAffineOpen_mem_and_subset
    (U := g ⁻¹ᵁ U s) (x := s) (hsU s).1
  refine (TopologicalSpace.IsOpenCover.mk (u := V) (top_unique fun s _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hsV s⟩)).isClosed_iff_coe_preimage.mpr fun s ↦ ?_
  have : IsAffine (U s).toScheme := hU s
  have : IsAffine (V s).toScheme := hV s
  -- Over `V` the family is the base change of `f⁻¹ U ⟶ U` along `V ⟶ U`.
  let g₁ : (V s).toScheme ⟶ (U s).toScheme := g.resLE (U s) (V s) (hVU s)
  have H₁ : IsPullback (Limits.pullback.snd g₁ (f ∣_ U s) ≫ (f ⁻¹ᵁ U s).ι)
      (Limits.pullback.fst g₁ (f ∣_ U s)) f ((V s).ι ≫ g) := by
    have h := (IsPullback.of_hasPullback g₁ (f ∣_ U s)).flip.paste_horiz
      (isPullback_morphismRestrict f (U s)).flip
    rwa [show g₁ ≫ (U s).ι = (V s).ι ≫ g from g.resLE_comp_ι (hVU s)] at h
  have H₂ : IsPullback (H.lift _ _ (H₁.w.trans (Category.assoc _ _ _).symm))
      (Limits.pullback.fst g₁ (f ∣_ U s)) f' (V s).ι :=
    .of_right (by rwa [H.lift_fst]) (H.lift_snd _ _ _) H
  have hset : (fun x : (V s).toScheme ↦ (V s).ι x) ⁻¹' {t | pullback (f'.fiberι t) c = 1} =
      {x | pullback ((Limits.pullback.fst g₁ (f ∣_ U s)).fiberι x)
        (pullback (H.lift _ _ (H₁.w.trans (Category.assoc _ _ _).symm)) c) = 1} :=
    Set.ext fun x ↦ (c.pullback_fiberι_pullback_eq_one_iff f' H₂ x).symm
  have hV := isClosed_setOf_pullback_fiberι_eq_one_of_isAffineHom (f ∣_ U s) g₁
    (pullback (H.lift _ _ (H₁.w.trans (Category.assoc _ _ _).symm)) c)
  exact hset ▸ hV

/-- **The fibre lies over the local scheme.** A line-bundle class trivial over the local scheme
`X ×_S Spec 𝒪_{S,s}` is trivial on the fibre `X_s`. -/
theorem pullback_fiberι_eq_one_of_pullback_fromSpecStalk {X S : Scheme.{u}} (π : X ⟶ S) (s : S)
    {c : LineBundleClass X} (h : pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c = 1) :
    pullback (π.fiberι s) c = 1 := by
  -- The fibre `π.fiberι s` is by definition `pullback.fst π (S.fromSpecResidueField s)`.
  rw [Scheme.Hom.fiberι]
  -- `Spec κ(s) ⟶ S` factors through `Spec 𝒪_{S,s}`, so the fibre maps to the local scheme.
  have h' := congrArg (pullback (Limits.pullback.lift
    (Limits.pullback.fst π (S.fromSpecResidueField s))
    (Limits.pullback.snd π (S.fromSpecResidueField s) ≫ Spec.map (S.residue s))
    (by rw [Limits.pullback.condition, Category.assoc, Scheme.fromSpecResidueField]))) h
  rwa [pullback_comp, Limits.pullback.lift_fst, pullback_one] at h'

section Field

variable {K : Type u} [Field K] {S X : Scheme.{u}} [S.Over (Spec (.of K))]
  [X.Over (Spec (.of K))] [IsReduced S] [IsLocallyNoetherian S] [IsProper (X ↘ Spec (.of K))]
  [GeometricallyIntegral (X ↘ Spec (.of K))]

/-- **The seesaw principle from a dense trivial locus.** Let `X` be a proper geometrically integral
scheme over a field `K` with a rational point `x₀`, and `S` a reduced locally Noetherian scheme
over `K`. A line-bundle class on `S ×_K X` which is trivial along the section `s ↦ (s, x₀)` and on
the fibres over a dense set of points of `S` is trivial. -/
theorem eq_one_of_dense_setOf_pullback_fiberι_eq_one {x₀ : Spec (.of K) ⟶ X}
    (hx₀ : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (c : LineBundleClass (Limits.pullback (S ↘ Spec (.of K)) (X ↘ Spec (.of K))))
    (hD : Dense {s : S | LineBundleClass.pullback
      ((Limits.pullback.fst (S ↘ Spec (.of K)) (X ↘ Spec (.of K))).fiberι s) c = 1})
    (he : LineBundleClass.pullback (Limits.pullback.lift (𝟙 S) ((S ↘ Spec (.of K)) ≫ x₀)
      (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) c = 1) :
    c = 1 := by
  set π := Limits.pullback.fst (S ↘ Spec (.of K)) (X ↘ Spec (.of K))
  have hall : {s : S | LineBundleClass.pullback (π.fiberι s) c = 1} = Set.univ := by
    rw [← (isClosed_setOf_pullback_fiberι_eq_one c π).closure_eq, hD.closure_eq]
  rw [eq_pullback_fst_of_geometrically_fiberwise_trivial hx₀ c fun L _ _ s ↦ ?_, he,
    LineBundleClass.pullback_one]
  exact (c.pullback_eq_one_iff_pullback_fiberι_eq_one π (IsPullback.of_hasPullback π s)).2
    (Set.eq_univ_iff_forall.mp hall _)

end Field

end LineBundleClass

end TauCeti.AlgebraicGeometry
