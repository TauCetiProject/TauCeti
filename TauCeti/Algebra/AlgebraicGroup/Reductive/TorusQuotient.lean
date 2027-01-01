/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Extension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.NormalSubgroup
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Solvable.Extension
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Torus.Recognition
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Solvable

/-!
# The quotient of a reductive group by a torus

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups of finite type over a field `k`,
with `G` reductive and `N` a torus. Then `Q` is reductive. This holds in every characteristic: the
inverse image in `G` of a smooth connected unipotent normal subgroup `U` of `Q` over the algebraic
closure is a smooth connected normal subgroup of `G`, hence reductive, and it is solvable as an
extension of `U` by a torus. So it is a torus, and its quotient `U` is both a torus and unipotent,
hence trivial.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.of_isShortExact_of_torus`: the quotient of a reductive group
  by a normal torus is reductive.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 19.
-/

public section

open CategoryTheory

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k]

open FiniteTypeCommHopfAlgCat in
/-- **The quotient of a reductive group by a normal torus is reductive.** -/
theorem of_isShortExact_of_torus {Q G N : FiniteTypeCommHopfAlgCat.{u, u} k}
    {p : Q.obj ⟶ G.obj} {i : G.obj ⟶ N.obj} (h : CommHopfAlgCat.IsShortExact p i)
    (hG : reductiveCommHopfAlgProperty k G) (hN : torusCommHopfAlgProperty k N) :
    reductiveCommHopfAlgProperty k Q := by
  let K := AlgebraicClosure k
  have hinj := h.faithfullyFlat.injective
  have hsmooth : Algebra.Smooth k Q := by
    have := hG.smooth
    exact (smoothCommHopfAlgProperty_iff _).1
      (p.hom.toAlgHom.smoothCommHopfAlgProperty_of_injective hinj)
  rw [reductiveCommHopfAlgProperty_iff]
  refine ⟨hsmooth, .of_injective p.hom.toAlgHom hinj hG.geometricallyConnected, fun I hI hc hu ↦ ?_⟩
  -- The inverse image `E` of the unipotent group `U` cut out by `I` is an extension of `U` by a
  -- torus. It is reductive as a normal subgroup of `G`, and solvable, hence a torus.
  have hK := h.baseChange K
  let q := CommHopfAlgCat.baseChangeMap (K := K) p
  let GK := FiniteTypeCommHopfAlgCat.baseChange (K := K) G
  let QK := FiniteTypeCommHopfAlgCat.baseChange (K := K) Q
  let E := I.map q.hom
  have hE := CommHopfAlgCat.isShortExact_quotientMap (Q := QK.obj) (G := GK.obj) q
    hK.faithfullyFlat I
  have hker : torusCommHopfAlgProperty K (quotient GK (CommHopfAlgCat.kernelHopfIdeal q)) :=
    (torusCommHopfAlgProperty K).prop_of_iso
      (X := FiniteTypeCommHopfAlgCat.baseChange (K := K) N)
      (ObjectProperty.isoMk _ hK.kernelIso.symm) (hN.baseChange K)
  obtain ⟨hu, hU⟩ := (smoothUnipotentCommHopfAlgProperty_iff _ _).1 hu
  have hU := (geometricallyUnipotentPointsCommHopfAlgProperty_iff K (quotient QK I).obj).2 hU
  have hE' : torusCommHopfAlgProperty K (quotient GK E) := by
    let e : quotient GK (CommHopfAlgCat.kernelHopfIdeal q) ≅ quotient (quotient GK E)
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.quotientMap I (I.map q.hom) q le_rfl)) :=
      ObjectProperty.isoMk _ hE.kernelIso.symm
    have hkerE := (torusCommHopfAlgProperty K).prop_of_iso e hker
    have : Coalgebra.IsCocomm K (CommHopfAlgCat.quotient (quotient GK E).obj
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.quotientMap I (I.map q.hom) q le_rfl))) := hkerE.isCocomm K _
    refine ((hG.baseChange (K := K)).quotient_of_isNormal E (hI.map q.hom) ?_ ?_)
      |>.torus_of_geometricallySolvable ?_
    · exact CommHopfAlgCat.algebraSmooth_of_algebraSmooth_quotient_kernelHopfIdeal _
        hE.faithfullyFlat ((smoothCommHopfAlgProperty_iff _).1 (hkerE.smooth K _))
    · exact .of_kernel hc _ hE.faithfullyFlat (hkerE.geometricallyConnected K _)
    · exact geometricallySolvablePointsCommHopfAlgProperty_of_kernel K
        (CommHopfAlgCat.quotientMap I (I.map q.hom) q le_rfl)
        (geometricallyUnipotentPointsCommHopfAlgProperty.geometricallySolvable hU)
        (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm K _)
  -- So `U` is a torus too, and a unipotent torus is trivial.
  have hT : torusCommHopfAlgProperty K (quotient QK I) :=
    hE'.of_injective (ObjectProperty.homMk (CommHopfAlgCat.quotientMap I (I.map q.hom) q le_rfl))
      hE.faithfullyFlat.injective
  have : IsReduced (quotient QK I) := isReduced_of_smooth K _
  exact eq_augmentation_of_geometricallySemisimple_of_geometricallyUnipotent QK I
    ((torusCommHopfAlgProperty_iff_isCocomm_and_geometricallySemisimplePoints _ hc).1 hT).2 hU

end TauCeti.reductiveCommHopfAlgProperty
