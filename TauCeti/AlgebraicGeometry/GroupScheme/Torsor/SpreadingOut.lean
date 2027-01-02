/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.Henselian
public import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Limits.ModObj
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Points of generic torsors over henselian rings with finite residue field

Let `G` be a smooth group scheme with connected fibres over a ring `R`, and let `X` be a torsor
under `G` over a localization `K` of `R`, for instance over the field of fractions of a domain. The
torsor is defined over `R[1/f]` for a single denominator `f`, as `Spec K` is the limit of the
principal open subschemes `Spec R[1/f]`. Let `O` be a henselian local `R`-algebra with finite
residue field in which `f` is invertible. By the theorem of Lang and Hensel's lemma
(`TauCeti.GroupScheme.exists_comp_hom_eq_of_finite_residueField`) the torsor over `R[1/f]` has a
point over `O`. Hence `X` has a point over every `K`-algebra `L` to which `O` maps.

The denominator `f` depends on `X` and not on `O`. For the ring of integers `R` of a number field
`K` this applies to the completions `O = 𝒪_v` and `L = K_v` at all but finitely many places `v`.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_forall_exists_comp_hom_eq_of_isTorsor`: the statement for a
  torsor over the limit of a cofiltered diagram of schemes with affine transition morphisms.
* `TauCeti.GroupScheme.exists_mem_forall_exists_comp_hom_eq`: the statement for a torsor over a
  localization of a ring.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* IV₃, Publ. Math. IHÉS 28
  (1966), §8.
* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555-563.
* B. Poonen, *Rational points on varieties*, Graduate Studies in Mathematics 186 (2017), Chapters
  3 and 6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

/-- **Points of a torsor over a limit of schemes.** Let `c.pt` be the limit of a cofiltered diagram
`D` of schemes with affine transition morphisms, and `X` a torsor over `c.pt` under the base change
of a smooth, quasi-compact and quasi-separated group scheme `G` with connected fibres over `T`,
where `c.pt ⟶ T` factors through a quasi-compact and quasi-separated member `D.obj i`. Then there is
a `j` with the following property. Let `O` be a henselian local ring with finite residue field and
`Z` a scheme over `Spec O`. If a morphism `z : Z ⟶ c.pt` extends to `Spec O` after projection to
`D.obj j`, then `z` lifts to `X`. -/
theorem _root_.CategoryTheory.Limits.IsLimit.exists_forall_exists_comp_hom_eq_of_isTorsor
    {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}} {c : Cone D}
    (hc : IsLimit c) [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] {T : Scheme.{u}} {i : I}
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)] (p : D.obj i ⟶ T)
    {b : c.pt ⟶ T} (hb : c.π.app i ≫ p = b) {G : Grp (Over T)} [Smooth G.X.hom]
    [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom] [∀ x, ConnectedSpace (G.X.hom.fiber x)]
    {X : Over c.pt} [ModObj ((Over.pullback b).mapGrp.obj G).X X]
    (hX : (Scheme.fppfTopology.over c.pt).IsTorsor ((Over.pullback b).mapGrp.obj G) X) :
    ∃ j : I, ∀ (O : CommRingCat.{u}) [HenselianLocalRing O] [Finite (ResidueField O)]
      {Z : Scheme.{u}} (q : Z ⟶ Spec O) (z : Z ⟶ c.pt) (a : Spec O ⟶ D.obj j),
      q ≫ a = z ≫ c.π.app j → ∃ s : Z ⟶ X.left, s ≫ X.hom = z := by
  let Gi := (Over.pullback p).mapGrp.obj G
  obtain ⟨_, -, hX'⟩ := hX.exists_modObj_of_iso (G' := (Over.pullback (c.π.app i)).mapGrp.obj Gi)
    ((Over.mapGrpPullbackCompOfEq _ hb).app G).symm
  have : QuasiCompact Gi.X.hom := inferInstanceAs (QuasiCompact (pullback.snd _ _))
  have : QuasiSeparated Gi.X.hom := inferInstanceAs (QuasiSeparated (pullback.snd _ _))
  have : Smooth Gi.X.hom := inferInstanceAs (Smooth (pullback.snd _ _))
  -- The torsor is the base change of a torsor `Y` over some member `D.obj j`.
  obtain ⟨j, g, Y, _, e, hY, -⟩ := hc.exists_isTorsor_pullback_iso Gi X hX'
  let Gj := (Over.pullback (D.map g)).mapGrp.obj Gi
  have : Smooth Gj.X.hom := inferInstanceAs (Smooth (pullback.snd _ _))
  have hGi (x : D.obj i) : ConnectedSpace (Gi.X.hom.fiber x) :=
    connectedSpace_fiber_pullback_snd_of_section (Over.w η[G.X]) p x
  have hGj (x : D.obj j) : ConnectedSpace (Gj.X.hom.fiber x) :=
    connectedSpace_fiber_pullback_snd_of_section (Over.w η[Gi.X]) _ x
  refine ⟨j, fun O _ _ Z q z a h ↦ ?_⟩
  -- `Y` has a point over `O` by Lang's theorem and Hensel's lemma; it restricts to `Z`.
  obtain ⟨t, rfl⟩ := exists_comp_hom_eq_of_finite_residueField O a
    Scheme.fppfTopology_le_fpqcTopology hY
  exact ⟨pullback.lift (q ≫ t) z (by rw [Category.assoc, h]) ≫ e.hom.left, by
    rw [Category.assoc, Over.w e.hom]
    exact pullback.lift_snd _ _ _⟩

/-- **Points of a generic torsor over henselian rings with finite residue field.** Let `K` be the
localization of a ring `R` at a submonoid `M`, and `X` a torsor over `K` under the base change of a
smooth, quasi-compact and quasi-separated group scheme `G` with connected fibres over `R`. Then
there is an `f` in `M` such that `X` has a point over `L` for every `K`-algebra `L` and every
henselian local `R`-algebra `O` with finite residue field mapping to `L` in which `f` is
invertible. -/
theorem exists_mem_forall_exists_comp_hom_eq {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    (M : Submonoid R) [IsLocalization M K] {G : Grp (Over (Spec (.of R)))} [Smooth G.X.hom]
    [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom] [∀ x, ConnectedSpace (G.X.hom.fiber x)]
    {X : Over (Spec (.of K))} [ModObj ((Over.pullback (Spec.algebraMap R K)).mapGrp.obj G).X X]
    (hX : (Scheme.fppfTopology.over (Spec (.of K))).IsTorsor
      ((Over.pullback (Spec.algebraMap R K)).mapGrp.obj G) X) :
    ∃ f ∈ M, ∀ (O L : Type u) [CommRing O] [HenselianLocalRing O] [Finite (ResidueField O)]
      [CommRing L] [Algebra R O] [Algebra R L] [Algebra K L] [Algebra O L] [IsScalarTower R K L]
      [IsScalarTower R O L], IsUnit (algebraMap R O f) →
      ∃ s : Spec (.of L) ⟶ X.left, s ≫ X.hom = Spec.algebraMap K L := by
  -- `Spec K` is the limit of the spectra of `R[1/f]`, for `f` a product of elements of `M`.
  let p (j : (Finset M)ᵒᵖ) := Spec.algebraMap R (M.localizationAwayDiagram.obj j.unop)
  obtain ⟨j, hj⟩ := IsLimit.exists_forall_exists_comp_hom_eq_of_isTorsor
    (M.localizationAwaySpecConeIsLimit K) (i := .op ∅) (p _)
    (M.localizationAwaySpecCone_π_app_comp_algebraMap K _) hX
  refine ⟨∏ x ∈ j.unop, (x : R), M.prod_mem fun x _ ↦ x.property,
    fun O L _ _ _ _ _ _ _ _ _ _ hO ↦ ?_⟩
  -- The structure morphism of `Spec O` extends to `Spec R[1/f]`, as `f` is invertible in `O`.
  obtain ⟨a, ha⟩ : ∃ a : Spec (.of O) ⟶ M.localizationAwaySpecDiagram.obj j,
      a ≫ p j = Spec.algebraMap R O := by
    let φ : M.localizationAwayDiagram.obj j.unop ⟶ .of R O :=
      eqToHom (M.localizationAwayDiagram_obj _) ≫ CommAlgCat.ofHom
        (IsLocalization.Away.liftAlgHom (∏ x ∈ j.unop, (x : R)) (f := Algebra.ofId R O) hO)
    refine ⟨Spec.map (CommRingCat.ofHom φ.hom.toRingHom), ?_⟩
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) φ.hom.comp_algebraMap
  refine hj (.of O) (Spec.algebraMap O L) (Spec.algebraMap K L) a ?_
  rw [← cancel_mono (p j), Category.assoc, Category.assoc, ha,
    M.localizationAwaySpecCone_π_app_comp_algebraMap K j]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

end TauCeti.GroupScheme
