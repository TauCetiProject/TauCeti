/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Fiber.Vanishing
import TauCeti.RingTheory.RingHom.Flat

/-!
# Base change of a contraction, by conditions on the fibres

Let `c : X ⟶ Q` be a contraction, that is, proper with `c_* 𝒪_X = 𝒪_Q`, and `q : Q ⟶ S` a morphism
to a locally Noetherian scheme with `c ≫ q` proper and flat. This file shows that `c` remains a
contraction after a base change `S' ⟶ S`, with `S'` arbitrary, when `Q` has affine charts whose
preimages in `X` are nonvanishing loci of sections of invertible sheaves `L`, and infinitely many
powers of `L` have no `H¹` on the fibres of `c ≫ q` at the points closed in a given affine open `U`
of `S`; the opens `U` must cover the image of `S'`.

By cohomology and base change the formation of the direct image of `Lⁿ` over `U` then commutes with
every base change, so over the preimage of each `U` in `S'` the criterion
`CategoryTheory.IsPullback.isContraction_of_isIso_pushforwardBaseChange_app` applies.

## Main results

* `CategoryTheory.IsPullback.isContraction_of_subsingletonCohomologyAtChartClosedPoints`: the
  criterion above.
* `CategoryTheory.IsPullback.isContraction_of_isRelativelyAmple`: the case of a class on `Q`,
  relatively ample over `S`, that pulls back to the class of `L`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.11,
  for cohomology and base change.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Q S X' Q' S' : Scheme.{u}} {c : X ⟶ Q} {q : Q ⟶ S} {g : S' ⟶ S} {c' : X' ⟶ Q'}
  {q' : Q' ⟶ S'} {gQ : Q' ⟶ Q} {gX : X' ⟶ X} [IsContraction c] [IsProper (c ≫ q)]
  [IsLocallyNoetherian S] (HX : IsPullback gX c' c gQ) (HQ : IsPullback gQ q' q g)
  {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hg : ⨆ i, g ⁻¹ᵁ U i = ⊤)
  (hflat : ∀ i (x : X), (c ≫ q) x ∈ U i → ((c ≫ q).stalkMap x).hom.Flat)

include HX HQ hg hflat

/-- **A criterion on the fibres for a contraction to be stable under base change.** Let `c : X ⟶ Q`
be a contraction and `q : Q ⟶ S` a morphism to a locally Noetherian scheme with `c ≫ q` proper. Let
`g : S' ⟶ S` be any morphism and `U i` affine opens of `S` that contain its image, such that `c ≫ q`
is flat at the points over the `U i`. Let `c'` be the base change of `c`, given by cartesian squares
`Q' = Q ×_S S'` and `X' = X ×_Q Q'`. Suppose that for every point `y` of `Q'` over some `g⁻¹ (U i)`
the image of `y` in `Q` has an affine open neighbourhood `D` such that `c⁻¹ D` is the nonvanishing
locus of a section, over the preimage of an affine open of `S`, of an invertible sheaf `L` on `X`
with the following property: for infinitely many `n` the power `Lⁿ` has vanishing `H¹` on the fibre
of `c ≫ q` at every point closed in `U i`. Then `c'` is a contraction. -/
theorem _root_.CategoryTheory.IsPullback.isContraction_of_subsingletonCohomologyAtChartClosedPoints
    (h : ∀ i (y : Q'), q' y ∈ g ⁻¹ᵁ U i → ∃ (L : InvertibleSheaf X) (W : S.Opens)
      (s : Γ(L.obj, (c ≫ q) ⁻¹ᵁ W)) (D : Q.Opens), IsAffineOpen W ∧ IsAffineOpen D ∧ gQ y ∈ D ∧
        c ⁻¹ᵁ D = L.obj.nonvanishingLocus s ∧ ∃ᶠ n in Filter.atTop,
          (c ≫ q).SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L n).obj (hU i) 1) :
    IsContraction c' := by
  -- Being a contraction is local on the target, so `S'` can be replaced by the preimage of `U i`.
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsContraction) (fun i ↦ q' ⁻¹ᵁ g ⁻¹ᵁ U i)
    (q'.iSup_preimage_eq_top hg) fun i ↦ ?_
  have HX' := (isPullback_morphismRestrict c' (q' ⁻¹ᵁ g ⁻¹ᵁ U i)).flip.paste_horiz HX
  have HQ' := (isPullback_morphismRestrict q' (g ⁻¹ᵁ U i)).flip.paste_horiz HQ
  refine HX'.isContraction_of_isIso_pushforwardBaseChange_app HQ' fun y ↦ ?_
  obtain ⟨L, W, s, D, hW, hD, hy, hs, h⟩ := h i y.val y.property
  obtain ⟨W', hW', hyW', -⟩ := exists_isAffineOpen_mem_and_subset
    (Opens.mem_top ((q' ∣_ g ⁻¹ᵁ U i) y))
  refine ⟨L, W, s, D, W', hW, hD, hW', hy, hyW', hs, h.mono fun n hn ↦ ?_⟩
  -- The direct image of `Lⁿ` commutes with the base change to the preimage of `U i`.
  have := (c ≫ q).isIso_pushforwardBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints
    (TauCeti.tensorPow L n).obj (fun _ : Unit ↦ U i) (fun _ ↦ hU i)
    (fun _ x hx ↦ .of_flat_of_smul_eq (mS := Module.compHom _ ((c ≫ q).stalkMap x).hom)
      _ (hflat i x hx) (MulAction.compHom_smul_def ((c ≫ q).stalkMap x).hom.toMonoidHom))
    (fun _ ↦ hn) (by simp) (HX'.paste_vert HQ')
  rw [← InvertibleSheaf.tensorPow_obj]
  infer_instance

/-- **A contraction to a scheme with a relatively ample class is stable under base change.** Let
`c : X ⟶ Q` be a contraction and `q : Q ⟶ S` a morphism to a locally Noetherian scheme with `c ≫ q`
proper. Let `b` be a class on `Q`, relatively ample for `q`, and `L` an invertible sheaf on `X` of
class `c^* b`. Let `g : S' ⟶ S` be any morphism and `U i` affine opens of `S` that contain its
image, such that `c ≫ q` is flat at the points over the `U i` and, for each `i` and each `d > 0`,
there are infinitely many `n` for which the power `L ^ (d * n)` has vanishing `H¹` on the fibre of
`c ≫ q` at every point closed in `U i`; it suffices that all large powers of `L` have. Then the base
change of `c`, given by cartesian squares `Q' = Q ×_S S'` and `X' = X ×_Q Q'`, is a contraction. -/
theorem _root_.CategoryTheory.IsPullback.isContraction_of_isRelativelyAmple {b : LineBundleClass Q}
    (hb : b.IsRelativelyAmple q) (L : InvertibleSheaf X)
    (hL : LineBundleClass.pullback c b = LineBundleClass.mk L)
    (h₁ : ∀ i (d : ℕ), 0 < d → ∃ᶠ n in Filter.atTop,
      (c ≫ q).SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L (d * n)).obj
        (hU i) 1) :
    IsContraction c' := by
  refine HX.isContraction_of_subsingletonCohomologyAtChartClosedPoints HQ U hU hg hflat
    fun i y _ ↦ ?_
  obtain ⟨d, W, s, D, hd, hW, hD, -, hy, hs⟩ := hb.exists_preimage_eq_nonvanishingLocus L hL (gQ y)
  refine ⟨TauCeti.tensorPow L d, W, s, D, hW, hD, hy, hs, (h₁ i d hd).mono fun n hn ↦ ?_⟩
  have ⟨e⟩ := L.nonempty_tensorPow_tensorPow_iso d n
  exact hn.of_iso e.symm

end TauCeti.AlgebraicGeometry
