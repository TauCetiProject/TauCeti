/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Tensor
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Filtration
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-!
# Ampleness on a finite closed cover

Let `X` be proper over a Noetherian ring and carry some ample line bundle. A line bundle `L` on `X`
is ample as soon as its restrictions to finitely many closed subschemes covering `X` are ample
(`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_forall_isAmple_pullback_subschemeι`). In
particular, on a scheme projective over a Noetherian ring, ampleness can be tested on the
irreducible components with their reduced structure
(`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_forall_irreducibleComponents`); this
applies to reducible and nonreduced schemes, such as nonreduced effective divisors on a surface.

The proof goes through the cohomological criterion
`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_mk_of_subsingleton_cohomology_one_closedPoint`.
If the closed subschemes `V(J₁), …, V(Jᵣ)` cover `X`, the product `J₁ ⋯ Jᵣ` vanishes everywhere,
so a power of it is zero on the Noetherian `X`. The ideal sheaf `I` of a closed point therefore
has a finite filtration `I ⊇ I K₁ ⊇ I K₁ K₂ ⊇ ⋯ ⊇ 0` whose factors `Kⱼ` are among the `Jᵢ`, and
each successive quotient is a coherent sheaf on some `V(Jᵢ)`. Serre vanishing on the `V(Jᵢ)`,
where `L` is ample, kills the higher cohomology of the twists of every quotient by high powers of
`L`, and hence that of the twists of `I`
(`Scheme.Hom.eventually_subsingleton_cohomology_tensorPow_ideal_of_mul_prod_eq_bot`).

This development is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), file
`QPainleve/AlgebraicGeometry/Cohomology/ClosedCover.lean`.

## References

* [The Stacks Project, Lemma 33.44.15, Tag 0B5Y](https://stacks.math.columbia.edu/tag/0B5Y),
  whose proof reduces to the irreducible components in this way, and
  [Lemma 30.17.2, Tag 0B5V](https://stacks.math.columbia.edu/tag/0B5V), descent of ampleness
  along finite surjective morphisms, which contains the closed cover statement for the finite
  surjective map from the disjoint union of the closed subschemes.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise III.5.7.
-/

public section

open CategoryTheory Filter Limits MonoidalCategory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of R)) [IsProper f]

include f in
/-- Serre vanishing for a coherent sheaf carried by a closed subscheme on which `L` is ample:
the twists `P ⊗ L^{⊗n} ⊗ i_* G` have no higher cohomology for large `n`. -/
private theorem eventually_subsingleton_cohomology_tensorPow_tensor_pushforward
    {Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    (G : Y.Modules) [G.IsQuasicoherent] [G.IsFiniteType]
    (L P : InvertibleSheaf X) (hL : (LineBundleClass.pullback i (LineBundleClass.mk L)).IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∀ q > 0,
      Subsingleton
        (Cohomology ((P.obj ⊗ TauCeti.tensorPow L.obj n) ⊗ (pushforward i).obj G) q) := by
  let L' := (InvertibleSheaf.pullback i).obj L
  have hL' : (LineBundleClass.mk L').IsAmple := by rwa [← LineBundleClass.pullback_mk]
  let P' := (Scheme.Modules.pullback i).obj P.obj
  filter_upwards [L'.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple hL' (i ≫ f)
    (G ⊗ P')] with n h q hq
  -- `i^* (P ⊗ L^{⊗n}) ≅ i^* P ⊗ (i^* L)^{⊗n}`, since pullback is monoidal.
  let epb : (Scheme.Modules.pullback i).obj (P.obj ⊗ TauCeti.tensorPow L.obj n) ≅
      P' ⊗ TauCeti.tensorPow L'.obj n :=
    (Functor.Monoidal.μIso (Scheme.Modules.pullback i) P.obj (TauCeti.tensorPow L.obj n)).symm ≪≫
      whiskerLeftIso P' ((Scheme.Modules.pullback i).mapTensorPowIso L.obj n)
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (P.obj ⊗ TauCeti.tensorPow L.obj n) := (P ⊗ L.objTensorPow n).property
  have h' : Subsingleton (Cohomology (G ⊗ P' ⊗ TauCeti.tensorPow L'.obj n) q) :=
    (subsingleton_cohomology_congr (α_ G P' _) q).mp (h q hq)
  exact (subsingleton_cohomology_congr (β_ _ _) q).mpr
    ((i.subsingleton_cohomology_tensor_pullback_iff_pushforward_tensor G _ epb q).mp h')

include f in
/-- **Vanishing along a filtration by products.** Let `I` be an ideal sheaf annihilated by a
product `J₁ ⋯ Jᵣ` of ideal sheaves, and `L` a line bundle ample on each closed subscheme
`V(Jᵢ)`. For every line bundle `P`, the twists `P ⊗ L^{⊗n} ⊗ I` have no higher cohomology once
`n` is large. -/
theorem eventually_subsingleton_cohomology_tensorPow_ideal_of_mul_prod_eq_bot
    (L P : InvertibleSheaf X) (I : X.IdealSheafData) (l : List X.IdealSheafData)
    (hl : I * l.prod = ⊥)
    (hL : ∀ J ∈ l, (LineBundleClass.pullback J.subschemeι (LineBundleClass.mk L)).IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∀ q > 0,
      Subsingleton (Cohomology ((P.obj ⊗ TauCeti.tensorPow L.obj n) ⊗ I.sheaf) q) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  induction l generalizing I with
  | nil =>
    rw [List.prod_nil, mul_one] at hl
    subst I
    exact Eventually.of_forall fun n q _ ↦ AddCommGrpCat.subsingleton_of_isZero
      ((cohomologyFunctor X q).map_isZero
        ((tensorLeft (P.obj ⊗ TauCeti.tensorPow L.obj n)).map_isZero isZero_sheaf_bot))
  | cons J l ih =>
    -- The short exact sequence `0 ⟶ I J ⟶ I ⟶ I ⧸ I J ⟶ 0`, whose quotient lives on `V(J)`.
    let j := (I * J).sheafHomOfLE (mul_le_of_le_one_right' (le_top : J ≤ ⊤))
    have := I.isIso_unit_app_cokernel_sheafHomOfLE_mul J
    let G := (Scheme.Modules.pullback J.subschemeι).obj (cokernel j)
    have : (cokernel j).IsFiniteType := isFiniteType_of_epi (cokernel.π j)
    filter_upwards [ih (I * J) (by rwa [List.prod_cons, ← mul_assoc] at hl)
        (fun K hK ↦ hL K (List.mem_cons_of_mem _ hK)),
      f.eventually_subsingleton_cohomology_tensorPow_tensor_pushforward J.subschemeι G L P
        (hL J List.mem_cons_self)] with n h₁ h₃ q hq
    -- `P ⊗ L^{⊗n}` is the underlying sheaf of a line bundle, hence finite locally free.
    let F : _root_.SheafOfModules X.ringCatSheaf := (P ⊗ L.objTensorPow n).obj
    have : (P.obj ⊗ TauCeti.tensorPow L.obj n).IsLocallyFree := inferInstanceAs F.IsLocallyFree
    have : (P.obj ⊗ TauCeti.tensorPow L.obj n).IsFiniteType := inferInstanceAs F.IsFiniteType
    have hS := Scheme.Modules.shortExact_map_tensorLeft (P.obj ⊗ TauCeti.tensorPow L.obj n)
      (TauCeti.cokernelSequence_shortExact j)
    exact subsingleton_cohomology_X₂ hS q (h₁ q hq) ((subsingleton_cohomology_congr
      (whiskerLeftIso _ (asIso ((pullbackPushforwardAdjunction J.subschemeι).unit.app
        (cokernel j)))) q).mpr (h₃ q hq))

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}

/-- **Ampleness on a finite closed cover.** On a scheme proper over a Noetherian ring and carrying
an ample class, a line-bundle class is ample if and only if its restrictions to finitely many
closed subschemes covering the underlying space are ample. The closed subschemes may carry any
scheme structure. -/
theorem isAmple_iff_forall_isAmple_pullback_subschemeι (f : X ⟶ Spec (.of R)) [IsProper f]
    {a A : LineBundleClass X} (hA : A.IsAmple) {ι : Type*} [Finite ι]
    (J : ι → X.IdealSheafData) (hcover : ∀ x : X, ∃ i, x ∈ (J i).support) :
    a.IsAmple ↔ ∀ i, (pullback (J i).subschemeι a).IsAmple := by
  classical
  refine ⟨fun h i ↦ h.pullback (J i).subschemeι, fun h ↦ ?_⟩
  obtain ⟨L, rfl⟩ := mk_surjective a
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := hA.compactSpace
  have : IsNoetherian X := {}
  have := Fintype.ofFinite ι
  -- A power of the product of the `J i` vanishes, since it vanishes at every point.
  obtain ⟨d, hd⟩ := (∏ i, J i).isNilpotent_of_support_eq_top (by
    refine SetLike.coe_injective (Set.eq_univ_of_forall fun x ↦ ?_)
    rw [coe_support_prod]
    obtain ⟨i, hi⟩ := hcover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  let l := (List.replicate d (Finset.univ.toList.map J)).flatten
  have hp : l.prod = 0 := by
    simpa only [l, List.prod_flatten, List.map_replicate, List.prod_replicate,
      ← Finset.prod_map_toList] using hd
  have hl (K : X.IdealSheafData) (hK : K ∈ l) : (pullback K.subschemeι (mk L)).IsAmple := by
    obtain ⟨_, hl', hK⟩ := List.mem_flatten.mp hK
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ((List.eq_of_mem_replicate hl') ▸ hK)
    exact h i
  -- Apply the cohomological criterion to the ideal sheaves of the closed points.
  refine isAmple_mk_of_subsingleton_cohomology_one_closedPoint L hA fun x _ P ↦ ?_
  have := f.eventually_subsingleton_cohomology_tensorPow_ideal_of_mul_prod_eq_bot L P
    (X.fromSpecResidueField x).ker l (by rw [hp, mul_zero, bot_eq_zero]) hl
  obtain ⟨n, hn⟩ := (this.and (eventually_gt_atTop 0)).exists
  exact ⟨n, hn.2, hn.1 1 Nat.one_pos⟩

/-- **Ampleness is tested on irreducible components.** A line-bundle class on a scheme projective
over a Noetherian ring is ample if and only if it is ample on every irreducible component, with
its reduced structure. This applies to reducible and nonreduced schemes. -/
theorem isAmple_iff_forall_irreducibleComponents [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (a : LineBundleClass X) :
    a.IsAmple ↔ ∀ C : irreducibleComponents X,
      (pullback (vanishingIdeal (⟨C.val, isClosed_of_mem_irreducibleComponents _ C.property⟩ :
        Closeds X)).subschemeι a).IsAmple := by
  obtain ⟨A, hA⟩ := Scheme.IsProjectiveOver.exists_isAmple R X
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have := hA.compactSpace
  have : IsNoetherian X := {}
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  refine isAmple_iff_forall_isAmple_pullback_subschemeι (X ↘ Spec (.of R)) hA _ fun x ↦ ?_
  refine ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩
  rw [← SetLike.mem_coe, coe_support_vanishingIdeal]
  exact mem_irreducibleComponent

end TauCeti.AlgebraicGeometry.LineBundleClass
