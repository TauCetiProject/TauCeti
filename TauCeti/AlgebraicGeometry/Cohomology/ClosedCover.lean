/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Copyright (c) 2026 The QPainleve contributors. All rights reserved. -/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Tensor
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Irreducible
import TauCeti.Topology.Spectral.ConstructibleTopology

/-!
# Ampleness on a closed cover

Let `X` be proper over a Noetherian ring. A line bundle `L` on `X` is ample as soon as its
restrictions to the closed subschemes of a family covering `X`, finite or not, are ample
(`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_forall_isAmple_pullback_subschemeι`); no
ample line bundle on `X` is assumed to exist. In particular ampleness can be tested on the
irreducible components with their reduced structure
(`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_forall_irreducibleComponents`); this
applies to reducible and nonreduced schemes, such as nonreduced effective divisors on a proper
surface.

The proof goes through the cohomological criterion
`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_mk_of_subsingleton_cohomology_one`.
Finitely many members of the family cover `X`: closed subsets of the Noetherian `X` are
constructible, and a cover of `X` by constructible subsets has a finite subcover.
If the closed subschemes `V(J₁), …, V(Jᵣ)` cover `X`, the product `J₁ ⋯ Jᵣ` vanishes everywhere,
so a power of it is zero on the Noetherian `X`. Every ideal sheaf `I` therefore
has a finite filtration `I ⊇ I K₁ ⊇ I K₁ K₂ ⊇ ⋯ ⊇ 0` whose factors `Kⱼ` are among the `Jᵢ`, and
each successive quotient is a coherent sheaf on some `V(Jᵢ)`. Serre vanishing on the `V(Jᵢ)`,
where `L` is ample, kills the higher cohomology of the twists of every quotient by high powers of
`L`, and hence that of the twists of `I`
(`Scheme.Hom.eventually_subsingleton_cohomology_tensorPow_ideal_of_mul_prod_eq_bot`).

This development is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), file
`QPainleve/AlgebraicGeometry/Cohomology/ClosedCover.lean`.

## References

* [The Stacks Project, Lemma 33.44.17, Tag 0B5Y](https://stacks.math.columbia.edu/tag/0B5Y),
  whose proof reduces to the irreducible components in this way, and
  [Lemma 30.17.2, Tag 0B5V](https://stacks.math.columbia.edu/tag/0B5V), descent of ampleness
  along finite surjective morphisms, which contains the closed cover statement for the finite
  surjective map from the disjoint union of the closed subschemes in a chosen finite subcover.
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
theorem eventually_subsingleton_cohomology_tensorPow_tensor_pushforward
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
  let epow := (Scheme.Modules.pullback i).mapTensorPowIso L.obj n ≪≫
    eqToIso (congrArg (fun N ↦ TauCeti.tensorPow N n) (InvertibleSheaf.pullback_obj_obj i L).symm)
  let epb : (Scheme.Modules.pullback i).obj (P.obj ⊗ TauCeti.tensorPow L.obj n) ≅
      P' ⊗ TauCeti.tensorPow L'.obj n :=
    (Functor.Monoidal.μIso (Scheme.Modules.pullback i) P.obj (TauCeti.tensorPow L.obj n)).symm ≪≫
      whiskerLeftIso P' epow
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
    -- The restriction sequence has quotient the pushforward of `I` restricted to `V(J)`.
    let G := (Scheme.Modules.pullback J.subschemeι).obj I.sheaf
    filter_upwards [ih (J * I) (by rwa [List.prod_cons, ← mul_assoc, mul_comm I J] at hl)
        (fun K hK ↦ hL K (List.mem_cons_of_mem _ hK)),
      f.eventually_subsingleton_cohomology_tensorPow_tensor_pushforward J.subschemeι G L P
        (hL J List.mem_cons_self)] with n h₁ h₃ q hq
    have hS := Scheme.Modules.shortExact_map_tensorLeft (P.obj ⊗ TauCeti.tensorPow L.obj n)
      (J.shortExact_restrictionSequence I)
    exact subsingleton_cohomology_X₂ hS q (h₁ q hq) (h₃ q hq)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}

/-- **Ampleness on a closed cover.** On a scheme proper over a Noetherian ring, a line-bundle
class is ample if and only if its restrictions to the closed subschemes of a family covering the
underlying space are ample. The family may be infinite, and the closed subschemes may carry any
scheme structure. -/
theorem isAmple_iff_forall_isAmple_pullback_subschemeι (a : LineBundleClass X)
    (f : X ⟶ Spec (.of R)) [IsProper f] {ι : Type*}
    (J : ι → X.IdealSheafData) (hcover : ∀ x : X, ∃ i, x ∈ (J i).support) :
    a.IsAmple ↔ ∀ i, (pullback (J i).subschemeι a).IsAmple := by
  classical
  refine ⟨fun h i ↦ h.pullback (J i).subschemeι, fun h ↦ ?_⟩
  obtain ⟨L, rfl⟩ := mk_surjective a
  have : IsNoetherian X := isNoetherian_of_finiteType f
  -- Finitely many members suffice: closed subsets of the Noetherian `X` are constructible.
  obtain ⟨t, ht⟩ := Topology.IsConstructible.exists_finset_iUnion_eq_univ
    (fun i ↦ ((NoetherianSpace.isCompact _).isConstructible
      (J i).support.isClosed.isOpen_compl).of_compl) (Set.iUnion_eq_univ_iff.mpr hcover)
  -- A power of the product of these `J i` vanishes, since it vanishes at every point.
  obtain ⟨d, hd⟩ := (∏ i ∈ t, J i).isNilpotent_of_support_eq_top (SetLike.coe_injective (by
    simpa only [support_finset_prod, Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion,
      Function.comp_apply, Closeds.coe_top] using ht))
  let l := (List.replicate d (t.toList.map J)).flatten
  have hp : l.prod = 0 := by
    simpa only [l, List.prod_flatten, List.map_replicate, List.prod_replicate,
      ← Finset.prod_map_toList] using hd
  have hl (K : X.IdealSheafData) (hK : K ∈ l) : (pullback K.subschemeι (mk L)).IsAmple := by
    obtain ⟨_, hl', hK⟩ := List.mem_flatten.mp hK
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ((List.eq_of_mem_replicate hl') ▸ hK)
    exact h i
  -- Apply the cohomological criterion: every ideal sheaf is annihilated by the zero product.
  refine isAmple_mk_of_subsingleton_cohomology_one L fun I ↦ ?_
  have := f.eventually_subsingleton_cohomology_tensorPow_ideal_of_mul_prod_eq_bot L
    (𝟙_ (InvertibleSheaf X)) I l (by rw [hp, mul_zero, bot_eq_zero]) hl
  obtain ⟨n, hn⟩ := (this.and (eventually_gt_atTop 0)).exists
  have h := hn.1 1 Nat.one_pos
  rw [ObjectProperty.tensorUnit_obj] at h
  exact ⟨n, hn.2, (subsingleton_cohomology_congr (whiskerRightIso (λ_ _) I.sheaf) 1).mp h⟩

/-- **Ampleness is tested on irreducible components.** A line-bundle class on a scheme proper
over a Noetherian ring is ample if and only if it is ample on every irreducible component, with
its reduced structure. This applies to reducible and nonreduced schemes. -/
theorem isAmple_iff_forall_irreducibleComponents (a : LineBundleClass X)
    (f : X ⟶ Spec (.of R)) [IsProper f] :
    a.IsAmple ↔ ∀ C : irreducibleComponents X,
      (pullback (vanishingIdeal (⟨C.val, isClosed_of_mem_irreducibleComponents _ C.property⟩ :
        Closeds X)).subschemeι a).IsAmple := by
  refine isAmple_iff_forall_isAmple_pullback_subschemeι a f _ fun x ↦ ?_
  refine ⟨irreducibleComponentOf x, ?_⟩
  rw [← SetLike.mem_coe, coe_support_vanishingIdeal]
  exact mem_irreducibleComponentOf x

end TauCeti.AlgebraicGeometry.LineBundleClass
