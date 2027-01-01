/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Quotient
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ClosedSubgroup
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Fiber.Finite
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Noetherian
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Sheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.ResidueFiber
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Local surjectivity of the Mumford map onto `Pic⁰`

Let `G` be a proper flat group scheme with geometrically integral fibres over a locally Noetherian
scheme `S`, for instance an abelian scheme, and let `L` be a line bundle on `G` whose kernel `K(L)`
is finite over `S`, for instance a relatively ample one. The Mumford map `φ_L` sends a `T`-point `a`
of `G` to the class of `t_a^* L ⊗ L⁻¹` in `Pic⁰(T)`. Over an algebraically closed field it is
surjective on points. This file proves the statement in families: every section `ξ` of `Pic⁰` over
an arbitrary `S`-scheme `T` is of the form `φ_L(a)` after an fppf cover of `T`, and the cover may be
taken finite and flat over the members of a Zariski cover of `T`.

If `T` is locally Noetherian, the closed subscheme `φ_L⁻¹(ξ)` of `G ×_S T` is finite, flat and
surjective over `T`, and it carries a tautological point `a`
(`TauCeti.AlgebraicGeometry.LineBundleClass.flat_subschemeι_pairingFiberIdeal_comp`). In general `ξ`
comes from a locally Noetherian test scheme, locally on `T`.

Since `Pic⁰` is an fpqc sheaf, it follows that `Pic⁰` is represented by the quotient of `G` by
`K(L)`: if `q : G ⟶ H` is a homomorphism which is an fpqc cover and has kernel `K(L)`, then `H`
represents `Pic⁰` and `q` is the Mumford morphism
(`TauCeti.GroupScheme.exists_mumfordPicardZeroMorphism_eq_of_isFinite_pairingKernelScheme`). For
ample `L` this is Mumford's construction of the dual of an abelian variety, in every characteristic
and over every locally Noetherian base over which the quotient exists.

## Main results

* `TauCeti.GroupScheme.exists_mumfordPicardZeroHom_eq_map_of_isLocallyNoetherian`: over a locally
  Noetherian `T`, each `ξ ∈ Pic⁰(T)` is in the image of `φ_L` after a finite flat surjective
  morphism to `T`.
* `TauCeti.GroupScheme.exists_mumfordPicardZeroHom_eq_map`: the same over an arbitrary `T`, near a
  given point.
* `TauCeti.GroupScheme.isLocallySurjective_mumfordPicardZeroMap_of_isFinite_pairingKernelScheme`:
  `φ_L` is locally surjective for the fppf topology and for each finer topology.
* `TauCeti.GroupScheme.exists_mumfordPicardZeroMorphism_eq_of_isFinite_pairingKernelScheme`: an fpqc
  quotient of `G` by `K(L)` represents `Pic⁰`.
* `TauCeti.GroupScheme.isLocallySurjective_mumfordPicardZeroMap_of_isRelativelyAmple` and
  `TauCeti.GroupScheme.exists_mumfordPicardZeroMorphism_eq_of_isRelativelyAmple`: these two results
  for a relatively ample `L`.

## References

* D. Mumford, *Abelian Varieties*, §§8, 13 and 23
* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, Chapter 6, §2
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

attribute [local instance] baseChangeMonObj

open LineBundleClass (cubeClass_eq_one mk)

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {L : InvertibleSheaf G.left}

open scoped CategoryTheory.Obj in
/-- Let `L` be a line bundle on `G` with `K(L)` finite over `S`, for instance a relatively ample
one, and let `T` be a locally Noetherian `S`-scheme. Then every `ξ ∈ Pic⁰(T)` is of the form
`φ_L(a)` after base change along a finite flat surjective morphism `T' ⟶ T`. -/
theorem exists_mumfordPicardZeroHom_eq_map_of_isLocallyNoetherian [IsProper G.hom] [Flat G.hom]
    [GeometricallyIntegral G.hom] [IsLocallyNoetherian S]
    (hL : IsFinite ((mk L).pairingKernelScheme.val : Grp (Over S)).X.hom)
    {T : Over S} [IsLocallyNoetherian T.left]
    (ξ : (rigidifiedPicardZeroFunctor G).obj (op T)) :
    ∃ (T' : Over S) (g : T' ⟶ T) (a : T' ⟶ G), IsFinite g.left ∧ Flat g.left ∧
      Surjective g.left ∧
        mumfordPicardZeroHom (cubeClass_eq_one (mk L)) T' a =
          (rigidifiedPicardZeroFunctor G).map g.op ξ := by
  let G' := (Over.pullback T.hom).obj G
  let c : LineBundleClass G'.left := LineBundleClass.pullback (pullback.fst G.hom T.hom) (mk L)
  have hc' := isFinite_pairingKernelScheme_pullback_fst G hL T.hom
  let d₀ := RigidifiedLineBundleClass.toLineBundleClass
    ((rigidifiedPicardZeroFunctorι G).app (op T) ξ)
  let d : LineBundleClass G'.left :=
    LineBundleClass.pullback (pullbackSymmetry T.hom G.hom).inv d₀
  have hd₀ : LineBundleClass.pullback (pullbackSymmetry T.hom G.hom).hom d = d₀ := by
    rw [LineBundleClass.pullback_comp, Iso.hom_inv_id, LineBundleClass.pullback_id]
  -- By definition of `Over.pullback`, `G'` is `G ×_S T` with its second projection. So its unit
  -- section and its Mumford class are those of the lemmas that compare `G ×_S T` along the symmetry
  -- with `T ×_S G` and its structure `baseChangeMonObj`.
  have hd : LineBundleClass.pullback η[G'].left d = 1 := by
    rw [← baseChangeMonObj_one_left_comp_pullbackSymmetry_hom, ← LineBundleClass.pullback_comp, hd₀]
    exact RigidifiedLineBundleClass.lineBundleClassPullback_toLineBundleClass_eq_one _
  have hd' : mumfordClass G' d = 1 := by
    rw [← mumfordClass_pullback_pullbackSymmetry_hom_eq_one_iff, hd₀]
    exact mem_rigidifiedPicardZeroSubgroup_iff_mumfordClass_eq_one.1
      (rigidifiedPicardZeroFunctorι_app_mem G ξ)
  let U : Over T.left := (c.pairingFiberIdeal d).subschemeOver G'.hom
  let b : U ⟶ G' := (c.pairingFiberIdeal d).subschemeOverι G'.hom
  let g : (Over.map T.hom).obj U ⟶ T := Over.homMk U.hom
  have hg : g.left = (c.pairingFiberIdeal d).subschemeι ≫ G'.hom := by simp [g, U]
  refine ⟨(Over.map T.hom).obj U, g, ((Over.mapPullbackAdj T.hom).homEquiv U G).symm b,
    hg ▸ LineBundleClass.isFinite_subschemeι_pairingFiberIdeal_comp hc' hd,
    hg ▸ LineBundleClass.flat_subschemeι_pairingFiberIdeal_comp hc' hd,
    hg ▸ LineBundleClass.surjective_subschemeι_pairingFiberIdeal_comp hc' hd hd', ?_⟩
  apply rigidifiedPicardZeroFunctorι_app_injective G
  rw [mumfordPicardZeroHom_apply, rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
    NatTrans.naturality_apply]
  exact mumfordPicardMap_app_homEquiv_symm_eq_map L _ b hd₀
    ((LineBundleClass.pairingFiberIdeal_le_ker_iff hd).1 (by
      rw [Scheme.IdealSheafData.subschemeOverι_left, (c.pairingFiberIdeal d).ker_subschemeι]))

/-- Let `L` be a line bundle on `G` with `K(L)` finite over `S`, for instance a relatively ample
one, and let `T` be an arbitrary `S`-scheme. Each point of `T` has an open neighbourhood `V` such
that `ξ ∈ Pic⁰(T)` is of the form `φ_L(a)` after base change along a finite flat surjective morphism
`T' ⟶ V` of finite presentation. -/
theorem exists_mumfordPicardZeroHom_eq_map [IsProper G.hom] [Flat G.hom]
    [GeometricallyIntegral G.hom] [IsLocallyNoetherian S]
    (hL : IsFinite ((mk L).pairingKernelScheme.val : Grp (Over S)).X.hom) {T : Over S}
    (ξ : (rigidifiedPicardZeroFunctor G).obj (op T)) (t : T.left) :
    ∃ (V : T.left.Opens) (T' : Over S) (g : T' ⟶ Over.mk (V.ι ≫ T.hom)) (a : T' ⟶ G),
      t ∈ V ∧ IsFinite g.left ∧ Flat g.left ∧ LocallyOfFinitePresentation g.left ∧
        Surjective g.left ∧ mumfordPicardZeroHom (cubeClass_eq_one (mk L)) T' a =
          (rigidifiedPicardZeroFunctor G).map (g ≫ Over.homMk V.ι).op ξ := by
  obtain ⟨V, W, q, ζ, ht, _, hζ⟩ :=
    exists_isLocallyNoetherian_rigidifiedPicardZeroFunctor_map_eq ξ t
  obtain ⟨W', g, a, _, _, _, ha⟩ :=
    exists_mumfordPicardZeroHom_eq_map_of_isLocallyNoetherian hL ζ
  have : LocallyOfFinitePresentation g.left := inferInstance
  have hq : pullback.fst q.left g.left ≫ V.ι ≫ T.hom = pullback.snd q.left g.left ≫ W'.hom := by
    rw [← Over.w g, ← pullback.condition_assoc, Over.w q]
    simp only [Over.mk_hom]
  let T' : Over S := Over.mk (pullback.fst q.left g.left ≫ V.ι ≫ T.hom)
  let g' : T' ⟶ Over.mk (V.ι ≫ T.hom) := Over.homMk (pullback.fst q.left g.left)
  let p : T' ⟶ W' := Over.homMk (pullback.snd q.left g.left) hq.symm
  have hp : p ≫ g = g' ≫ q := by
    ext1
    simp [p, g', pullback.condition]
  have hg' : g'.left = pullback.fst q.left g.left := Over.homMk_left _ _
  refine ⟨V, T', g', p ≫ a, ht, hg' ▸ inferInstance, hg' ▸ inferInstance, hg' ▸ inferInstance,
    hg' ▸ inferInstance, ?_⟩
  rw [← rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom, ha, op_comp, Functor.map_comp_apply,
    ← hζ]
  simp only [← Functor.map_comp_apply, ← op_comp, hp]

/-- For a line bundle `L` with `K(L)` finite over `S`, the Mumford map `φ_L` from the points of `G`
to `Pic⁰` is locally surjective for every topology on `S`-schemes that is induced by a topology on
schemes at least as fine as the fppf topology. -/
theorem isLocallySurjective_mumfordPicardZeroMap_of_isFinite_pairingKernelScheme
    [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom] [IsLocallyNoetherian S]
    (hL : IsFinite ((mk L).pairingKernelScheme.val : Grp (Over S)).X.hom)
    {J : GrothendieckTopology Scheme.{u}} (hJ : Scheme.fppfTopology ≤ J) :
    Presheaf.IsLocallySurjective (J.over S) (mumfordPicardZeroMap (cubeClass_eq_one (mk L))) := by
  refine Presheaf.isLocallySurjective_of_le (GrothendieckTopology.over_mono hJ S) _
    ((isLocallySurjective_mumfordPicardZeroMap_iff _ (cubeClass_eq_one (mk L))).2 fun T ξ ↦ ?_)
  choose V T' g a ht _ hg _ _ h using exists_mumfordPicardZeroHom_eq_map hL ξ
  let j (t : T.left) : Over.mk ((V t).ι ≫ T.hom) ⟶ T := Over.homMk (V t).ι
  refine ⟨_, GrothendieckTopology.bindOfArrows (f := j) (R := fun t ↦ .singleton (g t)) _ ?_
    fun t ↦ Scheme.generate_singleton_mem_fppfTopology_over (g t), ?_⟩
  · rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact Scheme.ofArrows_opens_mem_fppfTopology V
      (top_le_iff.1 fun t _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨t, ht t⟩)
  · rintro U _ ⟨_, k, _, ⟨t, _, ⟨⟩⟩, rfl⟩
    exact ⟨k ≫ a t, by rw [← rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom, h,
      ← Functor.map_comp_apply, ← op_comp]⟩

/-- **The dual as a quotient**: let `L` be a line bundle on `G` with `K(L)` finite over `S`, and let
`q : G ⟶ H` be a homomorphism which is an fpqc cover and has kernel `K(L)`. Then `H` represents
`Pic⁰`, in such a way that `q` is the Mumford morphism `φ_L`. -/
theorem exists_mumfordPicardZeroMorphism_eq_of_isFinite_pairingKernelScheme
    [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom] [IsLocallyNoetherian S]
    (hL : IsFinite ((mk L).pairingKernelScheme.val : Grp (Over S)).X.hom)
    {H : Over S} [MonObj H] (q : G ⟶ H) [IsMonHom q] [IsFpqcCover q.left]
    (hq : ∀ ⦃T : Over S⦄ (a : T ⟶ G), a ≫ q = 1 ↔ a ∈ LineBundleClass.pairingKernel (mk L) T) :
    ∃ hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy H,
      hP.mumfordPicardZeroMorphism (cubeClass_eq_one (mk L)) = q :=
  (exists_mumfordPicardZeroMorphism_eq_iff (cubeClass_eq_one (mk L)) q
    (IsFpqcCover.generate_singleton_mem_fpqcTopology_over q)
    (isSheaf_rigidifiedPicardZeroFunctor_fpqc G)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)).2
      ⟨hq, isLocallySurjective_mumfordPicardZeroMap_of_isFinite_pairingKernelScheme hL
        Scheme.fppfTopology_le_fpqcTopology⟩

/-- For a relatively ample line bundle `L`, the Mumford map `φ_L` from the points of `G` to `Pic⁰`
is locally surjective for every topology on `S`-schemes that is induced by a topology on schemes at
least as fine as the fppf topology. -/
theorem isLocallySurjective_mumfordPicardZeroMap_of_isRelativelyAmple [IsProper G.hom] [Flat G.hom]
    [GeometricallyIntegral G.hom] [IsLocallyNoetherian S]
    (hL : (mk L).IsRelativelyAmple G.hom) {J : GrothendieckTopology Scheme.{u}}
    (hJ : Scheme.fppfTopology ≤ J) :
    Presheaf.IsLocallySurjective (J.over S) (mumfordPicardZeroMap (cubeClass_eq_one (mk L))) :=
  isLocallySurjective_mumfordPicardZeroMap_of_isFinite_pairingKernelScheme
    (isFinite_pairingKernelScheme_of_isRelativelyAmple G hL) hJ

/-- **The dual as a quotient**, for ample line bundles: let `L` be a relatively ample line bundle on
`G`, and let `q : G ⟶ H` be a homomorphism which is an fpqc cover and has kernel `K(L)`. Then `H`
represents `Pic⁰`, in such a way that `q` is the Mumford morphism `φ_L`. -/
theorem exists_mumfordPicardZeroMorphism_eq_of_isRelativelyAmple [IsProper G.hom] [Flat G.hom]
    [GeometricallyIntegral G.hom] [IsLocallyNoetherian S]
    (hL : (mk L).IsRelativelyAmple G.hom) {H : Over S} [MonObj H] (q : G ⟶ H) [IsMonHom q]
    [IsFpqcCover q.left]
    (hq : ∀ ⦃T : Over S⦄ (a : T ⟶ G), a ≫ q = 1 ↔ a ∈ LineBundleClass.pairingKernel (mk L) T) :
    ∃ hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy H,
      hP.mumfordPicardZeroMorphism (cubeClass_eq_one (mk L)) = q :=
  exists_mumfordPicardZeroMorphism_eq_of_isFinite_pairingKernelScheme
    (isFinite_pairingKernelScheme_of_isRelativelyAmple G hL) q hq

end TauCeti.GroupScheme
