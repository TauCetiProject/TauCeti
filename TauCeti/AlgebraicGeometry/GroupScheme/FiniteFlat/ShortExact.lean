/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Projection
import TauCeti.AlgebraicGeometry.Descent.Immersion
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.GroupScheme.Rank
import TauCeti.AlgebraicGeometry.GroupScheme.TranslationQuotient
import TauCeti.AlgebraicGeometry.GroupScheme.Unramified
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Rank
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Comma.Over.LeftPullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Grp.Kernel
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# Short exact sequences of finite flat commutative group schemes

A sequence `A ⟶ G ⟶ Q` of finite locally free commutative group schemes over a scheme `S` is short
exact if `G ⟶ Q` is faithfully flat and `A` is its scheme-theoretic kernel
(`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact`). In such a sequence `A` is a
kernel and `Q` is a cokernel, the rank of `G` is the product of the ranks of `A` and `Q`, and the
sequence stays exact after every base change.

Every homomorphism `i : A ⟶ G` whose underlying morphism of schemes is a monomorphism is the first
map of a short exact sequence: the quotient of `G` by `A` is again finite locally free over `S`
(`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.exists_isShortExact`).

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact`: short exactness.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact.existsUnique_comp_eq_left_iff`
  and
  `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact.existsUnique_comp_eq_right_iff`:
  the universal properties of the two ends.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact.finrank_structureMap_eq_mul`:
  multiplicativity of the rank.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.isShortExact_iff_finrank_structureMap_eq_mul`
  (conversely, if `A` is the kernel of `G ⟶ Q` and the rank is multiplicative, then the sequence is
  short exact).
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact.exists_comp_right_eq_comp`:
  points of `Q` lift to `G` after a finite locally free surjective base change.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact.baseChange`: stability under
  base change.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact.etale_structureMap_iff`: the
  quotient is étale if and only if the subgroup is open.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.exists_isShortExact`: existence of quotients.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé V, Théorème 4.1.
* B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*, (4.39).
* J. Stix, *A course on finite flat group schemes and `p`-divisible groups*, lecture notes,
  Heidelberg, 2012, §9.1, for the argument that the monomorphism from the quotient of `G` by `A` to
  `Q` is an isomorphism when the ranks agree.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {S : Scheme.{u}} {A G Q H : FiniteFlatCommGroupScheme S}

/-- A sequence `A ⟶ G ⟶ Q` of finite flat commutative group schemes is **short exact** if `G ⟶ Q` is
flat and surjective and `A` is the fibre of `G ⟶ Q` over the unit section, that is, its
scheme-theoretic kernel. -/
structure IsShortExact (i : A ⟶ G) (p : G ⟶ Q) : Prop where
  /-- The first map is the scheme-theoretic kernel of the second. -/
  isPullback : IsPullback i.hom.hom.hom (toUnit A.toOver) p.hom.hom.hom η[Q.toOver]
  /-- The second map is flat. -/
  flat : Flat p.hom.hom.hom.left
  /-- The second map is surjective. -/
  surjective : Surjective p.hom.hom.hom.left

namespace IsShortExact

variable {i : A ⟶ G} {p : G ⟶ Q} (h : IsShortExact i p)

include h

/-- The first map of a short exact sequence is a monomorphism of schemes over the base. -/
theorem mono_hom_hom_hom : Mono i.hom.hom.hom :=
  ⟨fun _ _ hab ↦ h.isPullback.hom_ext hab (toUnit_unique _ _)⟩

/-- The first map of a short exact sequence is a monomorphism. -/
theorem mono : Mono i :=
  have := h.mono_hom_hom_hom
  (toGrp S ⋙ Grp.forget _).mono_of_mono_map this

/-- The second map of a short exact sequence is an epimorphism. -/
theorem epi : Epi p := by
  have := h.flat
  have := h.surjective
  have : Epi p.hom.hom.hom.left := Flat.epi_of_flat_of_surjective _
  exact (toGrp S ⋙ Grp.forget _ ⋙ Over.forget S).epi_of_epi_map this

/-- Consecutive maps of a short exact sequence compose to zero. -/
theorem hom_comp_hom_eq_zero : i.hom ≫ p.hom = 0 :=
  Grp.comp_eq_zero_of_isPullback i.hom p.hom h.isPullback

/-- The first map of a short exact sequence is a kernel of the second in `Grp (Over S)`: the
canonical homomorphism to the categorical kernel is an isomorphism. -/
theorem isIso_kernel_lift : IsIso (kernel.lift p.hom i.hom h.hom_comp_hom_eq_zero) := by
  let e := h.isPullback.isoIsPullback _ _ (GroupScheme.isPullback_kernel_hom p.hom)
  have he : (kernel.lift p.hom i.hom h.hom_comp_hom_eq_zero).hom.hom = e.hom := by
    apply GroupScheme.kernel_hom_ext
    rw [IsPullback.isoIsPullback_hom_fst]
    exact congrArg (fun f ↦ f.hom.hom) (kernel.lift_ι p.hom i.hom h.hom_comp_hom_eq_zero)
  -- The forgetful functor `Grp ⥤ Mon ⥤ Over` reflects isomorphisms.
  have : IsIso ((Grp.forget₂Mon _ ⋙ Mon.forget _).map
      (kernel.lift p.hom i.hom h.hom_comp_hom_eq_zero)) := by
    rw [Functor.comp_map, Mon.forget_map, Grp.forget₂Mon_map_hom, he]
    exact e.isIso_hom
  exact isIso_of_reflects_iso _ (Grp.forget₂Mon _ ⋙ Mon.forget _)

/-- **The universal property of the kernel.** A homomorphism to `G` factors uniquely through `A` if
and only if it is killed by `G ⟶ Q`. -/
theorem existsUnique_comp_eq_left_iff (f : H ⟶ G) :
    (∃! g : H ⟶ A, g ≫ i = f) ↔ f.hom ≫ p.hom = 0 := by
  have := h.isIso_kernel_lift
  have := h.mono
  constructor
  · rintro ⟨g, rfl, -⟩
    rw [comp_hom, Category.assoc, h.hom_comp_hom_eq_zero, comp_zero]
  · intro hf
    have hk : inv (kernel.lift p.hom i.hom h.hom_comp_hom_eq_zero) ≫ i.hom = kernel.ι p.hom := by
      rw [IsIso.inv_comp_eq, kernel.lift_ι]
    have hg : homMk (kernel.lift p.hom f.hom hf ≫
        inv (kernel.lift p.hom i.hom h.hom_comp_hom_eq_zero)) ≫ i = f := by
      apply hom_ext
      rw [comp_hom, homMk_hom, Category.assoc, hk, kernel.lift_ι]
    exact ⟨_, hg, fun g hg' ↦ (cancel_mono i).mp (hg'.trans hg.symm)⟩

/-- **The universal property of the quotient.** A homomorphism from `G` factors uniquely through `Q`
if and only if it kills `A`. -/
theorem existsUnique_comp_eq_right_iff (f : G ⟶ H) :
    (∃! g : Q ⟶ H, p ≫ g = f) ↔ i.hom ≫ f.hom = 0 := by
  have := h.isIso_kernel_lift
  have : Flat ((toGrp S).map p).hom.hom.left := by rw [toGrp_map]; exact h.flat
  have : Surjective ((toGrp S).map p).hom.hom.left := by rw [toGrp_map]; exact h.surjective
  have : QuasiCompact ((toGrp S).map p).hom.hom.left := by rw [toGrp_map]; infer_instance
  rw [GroupScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero_of_fullyFaithful
    (fullyFaithfulToGrp S), toGrp_map, toGrp_map,
    ← cancel_epi (kernel.lift p.hom i.hom h.hom_comp_hom_eq_zero), kernel.lift_ι_assoc, comp_zero]

/-- **The rank of a quotient map is the rank of the subgroup.** In a short exact sequence
`A ⟶ G ⟶ Q`, the rank of `G ⟶ Q` at a point `y` of `Q` is the rank of `A` at the image of `y` in
the base. -/
theorem finrank_hom_hom_hom_left (y : Q.carrier) :
    p.hom.hom.hom.left.finrank y = A.structureMap.finrank (Q.structureMap y) := by
  have := h.flat
  have := h.surjective
  exact GroupScheme.finrank_left_eq_finrank_of_isKernelPair i.hom.hom.hom p.hom.hom.hom
    (isKernelPair_rightTranslationAlong_of_isPullback_one _ _ h.isPullback) y

/-- **Points of the quotient lift locally.** In a short exact sequence `A ⟶ G ⟶ Q`, every point of
`Q` lifts to a point of `G` after a finite locally free surjective base change. -/
theorem exists_comp_right_eq_comp {Z : Over S} (x : Z ⟶ Q.toOver) :
    ∃ (Z' : Over S) (c : Z' ⟶ Z) (y : Z' ⟶ G.toOver), IsFinite c.left ∧ Flat c.left ∧
      LocallyOfFinitePresentation c.left ∧ Surjective c.left ∧ y ≫ p.hom.hom.hom = c ≫ x :=
  ⟨_, Over.leftPullbackFst x p.hom.hom.hom, Over.leftPullbackSnd _ _,
    MorphismProperty.leftPullbackFst_left (P := @IsFinite) _ _ inferInstance,
    MorphismProperty.leftPullbackFst_left (P := @Flat) _ _ h.flat,
    MorphismProperty.leftPullbackFst_left (P := @LocallyOfFinitePresentation) _ _ inferInstance,
    MorphismProperty.leftPullbackFst_left (P := @Surjective) _ _ h.surjective,
    (Over.leftPullback_condition _ _).symm⟩

/-- **The rank is multiplicative in short exact sequences.** -/
theorem finrank_structureMap_eq_mul (s : S) :
    G.structureMap.finrank s = A.structureMap.finrank s * Q.structureMap.finrank s := by
  have := h.flat
  have := h.surjective
  have hp : p.hom.hom.hom.left ≫ Q.structureMap = G.structureMap := Over.w p.hom.hom.hom
  rw [← hp]
  exact Scheme.Hom.finrank_comp_of_fiber _ _ fun y hy ↦ hy ▸ h.finrank_hom_hom_hom_left y

/-- **Short exact sequences are stable under base change.** -/
theorem baseChange {T : Scheme.{u}} (f : T ⟶ S) :
    IsShortExact ((baseChangeFunctor f).map i) ((baseChangeFunctor f).map p) := by
  -- On group objects, the base changes of `i` and `p` are their images under `Over.pullback f`.
  have key : ∀ (A' G' Q' : Grp (Over T))
      (hA : (Over.pullback f).mapGrp.obj (Grp.mk A.toOver) = A')
      (hG : (Over.pullback f).mapGrp.obj (Grp.mk G.toOver) = G')
      (hQ : (Over.pullback f).mapGrp.obj (Grp.mk Q.toOver) = Q') (a : A' ⟶ G') (b : G' ⟶ Q'),
      a = eqToHom hA.symm ≫ (Over.pullback f).mapGrp.map i.hom ≫ eqToHom hG →
      b = eqToHom hG.symm ≫ (Over.pullback f).mapGrp.map p.hom ≫ eqToHom hQ →
      IsPullback a.hom.hom (toUnit A'.X) b.hom.hom η[Q'.X] ∧ Flat b.hom.hom.left ∧
        Surjective b.hom.hom.left := by
    rintro _ _ _ rfl rfl rfl _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hp := Over.isPullback_pullback_map_left f p.hom.hom.hom
    refine ⟨?_, MorphismProperty.of_isPullback hp.flip h.flat,
      MorphismProperty.of_isPullback hp.flip h.surjective⟩
    exact Over.isPullback_pullback_map_one f h.isPullback
  obtain ⟨h₁, h₂, h₃⟩ := key _ _ _ (A.grpMk_baseChange f).symm (G.grpMk_baseChange f).symm
    (Q.grpMk_baseChange f).symm _ _ (baseChangeFunctor_map_hom f i) (baseChangeFunctor_map_hom f p)
  exact ⟨h₁, h₂, h₃⟩

/-- **Étale quotients.** In a short exact sequence `A ⟶ G ⟶ Q`, the quotient `Q` is étale if and
only if `A` is an open subgroup scheme of `G`. -/
theorem etale_structureMap_iff :
    Etale Q.structureMap ↔ IsOpenImmersion i.hom.hom.hom.left := by
  have := h.flat
  have := h.surjective
  have : LocallyOfFiniteType Q.toOver.hom := inferInstanceAs (LocallyOfFiniteType Q.structureMap)
  have hu := GroupScheme.formallyUnramified_hom_iff_isOpenImmersion_one Q.toOver
  have hp : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme)
      p.hom.hom.hom.left := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  -- `i` is the base change of the unit section of `Q` along the fppf cover `p`.
  have hi : IsOpenImmersion i.hom.hom.hom.left ↔ IsOpenImmersion η[Q.toOver].left :=
    MorphismProperty.iff_of_isPullback (P := @IsOpenImmersion)
      (h.isPullback.map (Over.forget S)) hp
  rw [hi]
  refine ⟨fun _ ↦ hu.mp (inferInstanceAs (FormallyUnramified Q.structureMap)), fun h1 ↦ ?_⟩
  have : FormallyUnramified Q.structureMap := hu.mpr h1
  exact .of_formallyUnramified_of_flat _

end IsShortExact

/-- **Quotients of finite flat commutative group schemes.** A homomorphism `i : A ⟶ G` of finite
flat commutative group schemes which is a monomorphism of schemes is the first map of a short exact
sequence. -/
theorem exists_isShortExact (i : A ⟶ G) [Mono i.hom.hom.hom] :
    ∃ (Q : FiniteFlatCommGroupScheme S) (p : G ⟶ Q), IsShortExact i p := by
  have : IsAffineHom (toUnit G.toOver).left := by
    rw [Over.toUnit_left]
    exact inferInstanceAs (IsAffineHom G.structureMap)
  have : IsFinite (Grp.mk A.toOver).X.hom := A.finite
  have : Flat (Grp.mk A.toOver).X.hom := A.flat
  have : LocallyOfFinitePresentation (Grp.mk A.toOver).X.hom := A.locallyOfFinitePresentation
  obtain ⟨Q, p, -, -, -, hk, hf, hfl, hs, hl⟩ :=
    GroupScheme.exists_quotient_of_comp_eq_one i.hom.hom.hom (toUnit G.toOver)
      (toUnit_unique _ _)
  obtain ⟨grp, comm, hpm⟩ :=
    GroupScheme.exists_commGrpObj_of_isKernelPair_rightTranslationAlong_of_flat i.hom.hom.hom p hk
  -- The structure map of the quotient inherits its properties from that of `G`, along `p`.
  have hp : p.left ≫ Q.hom = G.structureMap := Over.w p
  have : IsFinite (p.left ≫ Q.hom) := hp ▸ inferInstance
  have : Flat (p.left ≫ Q.hom) := hp ▸ inferInstance
  have : LocallyOfFinitePresentation (p.left ≫ Q.hom) := hp ▸ inferInstance
  have : LocallyOfFinitePresentation Q.hom := .of_comp_isFinite_flat_surjective p.left Q.hom
  have : IsSeparated Q.hom := .of_comp_surjective p.left Q.hom
  have : IsFinite Q.hom := .of_surjective_of_isIntegralHom_comp p.left Q.hom
  have : Flat Q.hom := Flat.of_comp_surjective p.left Q.hom
  let q : Grp.mk G.toOver ⟶ Grp.mk Q := Grp.ofHom p
  refine ⟨ofGrp (Grp.mk Q), homMk q, ?_, hfl, hs⟩
  have h := isPullback_one_of_isKernelPair_rightTranslationAlong i.hom.hom.hom p hk
  rwa [IsMonHom.one_hom] at h

/-- **Exactness is detected by ranks.** Let `A` be the scheme-theoretic kernel of a homomorphism
`p : G ⟶ Q` of finite flat commutative group schemes. The sequence `A ⟶ G ⟶ Q` is short exact,
that is, `p` is flat and surjective, if and only if the rank of `G` is the product of the ranks of
`A` and `Q`. -/
theorem isShortExact_iff_finrank_structureMap_eq_mul {i : A ⟶ G} {p : G ⟶ Q}
    (h : IsPullback i.hom.hom.hom (toUnit A.toOver) p.hom.hom.hom η[Q.toOver]) :
    IsShortExact i p ↔ ∀ s, G.structureMap.finrank s =
      A.structureMap.finrank s * Q.structureMap.finrank s := by
  refine ⟨fun hp s ↦ hp.finrank_structureMap_eq_mul s, fun hr ↦ ?_⟩
  have : Mono i.hom.hom.hom := h.mono_fst_of_mono
  obtain ⟨H, q, hq⟩ := exists_isShortExact i
  obtain ⟨j, rfl, -⟩ :=
    (hq.existsUnique_comp_eq_right_iff p).2 (Grp.comp_eq_zero_of_isPullback i.hom p.hom h)
  have := hq.flat
  have := hq.surjective
  -- `j : H ⟶ Q` is a closed immersion of finite flat schemes of the same rank.
  have : Mono j.hom.hom.hom := GroupScheme.mono_of_isPullback_comp q.hom.hom.hom j.hom.hom.hom
    (hq.isPullback.w.trans Hom.one_def.symm) h
  have : IsFinite H.toOver.hom := H.finite
  have : IsFinite Q.toOver.hom := Q.finite
  have := j.hom.hom.hom.isClosedImmersion_left
  have hj : j.hom.hom.hom.left ≫ Q.structureMap = H.structureMap := Over.w j.hom.hom.hom
  have : Flat (j.hom.hom.hom.left ≫ Q.structureMap) := hj ▸ H.flat
  have : IsIso j.hom.hom.hom.left := by
    rw [Scheme.Hom.isIso_iff_finrank_comp_eq _ Q.structureMap, hj]
    ext s
    have hA : 0 < A.structureMap.finrank s := GroupScheme.finrank_pos s
    exact Nat.eq_of_mul_eq_mul_left hA ((hq.finrank_structureMap_eq_mul s).symm.trans (hr s))
  have hqj : (q ≫ j).hom.hom.hom.left = q.hom.hom.hom.left ≫ j.hom.hom.hom.left := by
    rw [comp_hom, Grp.comp_hom_hom, Over.comp_left]
  exact ⟨h, hqj ▸ inferInstance, hqj ▸ inferInstance⟩

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
