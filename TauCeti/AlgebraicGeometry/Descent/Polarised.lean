/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum.Effective
public import TauCeti.AlgebraicGeometry.Descent.RelativelyAmple
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Polarised descent, with the polarisation

Along a surjective, flat and quasi-compact `p : S' ⟶ S`, a descent datum `D` on a scheme
`X ⟶ S'` carrying a relatively ample invertible sheaf `L` with a compatible descent datum `φ` is
effective (in `TauCeti.DescentDatum`, this is
`exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple`), with descended scheme
`Y ⟶ S` and quotient map `q : X ≅ Y ×_S S' ⟶ Y`, a base change of `p`
(`TauCeti.DescentDatum.Hom.isPullback_hom`). This file descends the polarisation together with the
scheme. The quotient map identifies the action space of `D` with the kernel pair of `q`, so `φ` is
a descent datum along `q` (`TauCeti.DescentDatum.ModuleDatum.descentData`), and fpqc descent of
invertible sheaves descends `L` to an invertible sheaf `L'` on `Y` with `q^* L' ≅ L`
(`TauCeti.DescentDatum.ModuleDatum.pullback_mk_eq_mk_of_iso_descentData`). Since relative
ampleness can be tested after the base change `p`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_pullback_iff_of_isPullback`), the
sheaf `L'` is relatively ample over `S`.

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum.pullback_mk_eq_mk_of_iso_descentData`: an invertible sheaf on
  `T` whose canonical descent datum along `q` is isomorphic to that of `φ` pulls back to the class
  of the invertible sheaf carrying `φ`.
* `exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple`, in
  `TauCeti.DescentDatum`: **polarised descent, with the polarisation**. The scheme descends, and
  its relatively ample invertible sheaf descends to a relatively ample invertible sheaf on the
  descended scheme.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1 and §7.
* The Stacks Project, Chapter *Descent*, Sections *Descent of quasi-coherent sheaves* and
  *Descent data for schemes over schemes*.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum

variable {S S' T : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}

/-- The second projection `S' ×_S X ⟶ X`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)

/-- If the canonical descent datum along `q` of an invertible sheaf `L'` on `T` is isomorphic to
the descent datum `φ.descentData hq` of an invertible sheaf `L` on `X`, then `q^* L' ≅ L`: the
class of `L` is the pullback of the class of `L'`. -/
theorem ModuleDatum.pullback_mk_eq_mk_of_iso_descentData {D : DescentDatum p X} {q : X.left ⟶ T}
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) (hq : IsPullback D.act pr₂ q q)
    {L' : InvertibleSheaf T}
    (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj
      ((InvertibleSheaf.toQuasicoherent T).obj L') ≅ φ.descentData hq) :
    LineBundleClass.pullback q (LineBundleClass.mk L') = LineBundleClass.mk L := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  -- `isoApp e ()` is an isomorphism of quasi-coherent sheaves from the pullback of `L'` along `q`
  -- to the sheaf carrying `φ.descentData hq`. Its underlying source and target are identified with
  -- `q^* L'` and `L` by `qcohPseudofunctor_map_toFunctor_obj_obj` and `descentData_obj_obj`. What
  -- remains holds by unfolding: `q.op.toLoc.as.unop` is `q`, and `InvertibleSheaf.toQuasicoherent`
  -- only forgets invertibility, so the underlying sheaf of its value at `L'` is `L'.obj`.
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj q L') ≪≫
    eqToIso (qcohPseudofunctor_map_toFunctor_obj_obj q.op.toLoc
      ((InvertibleSheaf.toQuasicoherent T).obj L')).symm ≪≫
    (SheafOfModules.isQuasicoherent X.left.ringCatSheaf).ι.mapIso
      (Pseudofunctor.DescentData.isoApp e ()) ≪≫ eqToIso (φ.descentData_obj_obj hq ())⟩

/-- **Polarised descent, with the polarisation.** Along a surjective, flat and quasi-compact
`p : S' ⟶ S`, let `D` be a descent datum on `X ⟶ S'` and `L` a relatively ample invertible sheaf on
`X` with a compatible descent datum `φ`. Then `D` is effective, with descended scheme `Y ⟶ S` and
`g : Y ×_S S' ≅ X`, and `L` descends along the quotient map `X ≅ Y ×_S S' ⟶ Y` to an invertible
sheaf `L'` on `Y`, relatively ample over `S`: the canonical descent datum of `L'` along the quotient
map is isomorphic to the one given by `φ`. -/
theorem exists_baseChange_hom_isIso_and_isRelativelyAmple_invertibleSheaf_of_isRelativelyAmple
    [Surjective p] [Flat p] [QuasiCompact p] (D : DescentDatum p X) (L : InvertibleSheaf X.left)
    (φ : D.ModuleDatum L.obj) (hL : (LineBundleClass.mk L).IsRelativelyAmple X.hom) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D) (_ : IsIso g.hom) (L' : InvertibleSheaf Y.left),
      (LineBundleClass.mk L').IsRelativelyAmple Y.hom ∧
        Nonempty ((qcohPseudofunctor.toDescentData
          (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
            ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅
          φ.descentData g.isPullback_act_snd) := by
  obtain ⟨Y, g, hg⟩ := exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple D L φ hL
  obtain ⟨L', ⟨e⟩⟩ := exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology _
    (Scheme.Hom.ofArrows_mem_fpqcTopology _) (φ.descentData g.isPullback_act_snd)
    fun i ↦ (φ.descentData_obj_obj _ i).symm ▸ L.property
  refine ⟨Y, g, hg, L', ?_, ⟨e⟩⟩
  rw [← LineBundleClass.isRelativelyAmple_pullback_iff_of_isPullback g.isPullback_hom,
    φ.pullback_mk_eq_mk_of_iso_descentData _ e]
  exact hL

end TauCeti.DescentDatum
