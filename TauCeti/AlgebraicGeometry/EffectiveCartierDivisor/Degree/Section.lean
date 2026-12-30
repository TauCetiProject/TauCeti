/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonvanishing
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.One
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Fixed-degree divisors from fibrewise nonzero sections

On a smooth proper family of integral curves, the zero scheme of a line bundle section that is
nonzero on every residue fibre is a finite flat relative Cartier divisor
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.isRelativeEffectiveCartier_zeroIdealSheaf`, which only
needs a flat family locally of finite presentation). Its rank at a point of the base is the degree
of the line bundle on the fibre there
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.finrank_zeroIdealSheaf`). If the fibre degree of the
line bundle is constant, it is the degree of this relative divisor
(`TauCeti.AlgebraicGeometry.relativeEffectiveCartierDegreeOfSection`).

If the line bundle has degree one on every fibre, the zero scheme is therefore the divisor `[P]` of
a unique section `P` of the family
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusSection`,
`TauCeti.AlgebraicGeometry.InvertibleSheaf.existsUnique_comp_eq_id_and_ker_eq_zeroIdealSheaf`),
which only depends on the zero scheme
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusSection_congr`).
This degree-one divisor–section correspondence commutes with arbitrary base change
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusSection_comp_of_isPullback`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.1–2.2.
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry

universe u

/-- On a smooth proper family of curves, the dual of a line bundle has the opposite degree on
every integral residue fibre. -/
theorem InvertibleSheaf.eulerDegree_fiber_dual {S X : Scheme.{u}} {f : X ⟶ S} [IsProper f]
    [SmoothOfRelativeDimension 1 f] (L : InvertibleSheaf X) (y : S) [IsIntegral (f.fiber y)] :
    letI := f.fiberOverSpecResidueField y
    ((InvertibleSheaf.pullback (f.fiberι y)).obj L.dual).eulerDegree (S.residueField y) =
      -((InvertibleSheaf.pullback (f.fiberι y)).obj L).eulerDegree (S.residueField y) := by
  let := f.fiberOverSpecResidueField y
  let K := S.residueField y
  have : IsProper (f.fiber y ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (f.fiberToSpecResidueField y))
  have : SmoothOfRelativeDimension 1 (f.fiber y ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (f.fiberToSpecResidueField y))
  have (j : ℕ) : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (f.fiber y)).obj j) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth _ j
  rw [InvertibleSheaf.eulerDegree_congr K ((SheafOfModules.isInvertible _).ι.mapIso
    (L.pullbackDualIso (f.fiberι y))), InvertibleSheaf.eulerDegree_dual]

section Family

variable {S X : Scheme.{u}} (f : X ⟶ S)
  {T : (Over S)ᵒᵖ} (L : InvertibleSheaf (pullback T.unop.hom f)) (s : Γ(L.obj, ⊤))

variable [∀ t : T.unop.left, IsIntegral ((pullback.fst T.unop.hom f).fiber t)] (d : ℕ)
  (hs : ∀ t : T.unop.left, ((pullback.fst T.unop.hom f).fiberι t).pullbackSections L.obj ⊤ s ≠ 0)

variable [IsProper f] [SmoothOfRelativeDimension 1 f]
  (hd : ∀ t : T.unop.left, letI := (pullback.fst T.unop.hom f).fiberOverSpecResidueField t
    ((InvertibleSheaf.pullback ((pullback.fst T.unop.hom f).fiberι t)).obj L).eulerDegree
      (T.unop.left.residueField t) = d)

include hd in
private theorem eulerDegree_pullback_dual (t : T.unop.left) :
    letI := (pullback.fst T.unop.hom f).fiberOverSpecResidueField t
    ((InvertibleSheaf.pullback ((pullback.fst T.unop.hom f).fiberι t)).obj L.dual).eulerDegree
      (T.unop.left.residueField t) = -(d : ℤ) := by
  rw [L.eulerDegree_fiber_dual, hd t]

/-- The zeros of a section that is nonzero on every integral residue fibre give a relative
effective Cartier divisor of degree equal to the constant fibre degree of its line bundle. -/
def relativeEffectiveCartierDegreeOfSection :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T :=
  relativeEffectiveCartierDegreeOfFunctional f L.dual (L.sectionFunctional s) d
    (fun t ↦ L.mono_pullback_sectionFunctional _ (hs t)) (eulerDegree_pullback_dual f L d hd)

/-- The underlying ideal is the zero ideal of the given section. -/
@[simp]
theorem relativeEffectiveCartierDegreeOfSection_val :
    (relativeEffectiveCartierDegreeOfSection f L s d hs hd).val.val = L.zeroIdealSheaf s := by
  rw [relativeEffectiveCartierDegreeOfSection, relativeEffectiveCartierDegreeOfFunctional_val,
    L.imageIdealSheaf_sectionFunctional]

/-- Pulling back the divisor of a section to another integral-fibre family gives the divisor
of the pulled-back section. -/
theorem relativeEffectiveCartierDegreeOfSection_map
    {T' : (Over S)ᵒᵖ} [∀ t : T'.unop.left, IsIntegral ((pullback.fst T'.unop.hom f).fiber t)]
    (τ : T ⟶ T') :
    let g := ((Over.pullback f).map τ.unop).left
    let H := Over.isPullback_pullback_map_left f τ.unop
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map τ
      (relativeEffectiveCartierDegreeOfSection f L s d hs hd) =
      relativeEffectiveCartierDegreeOfSection f ((InvertibleSheaf.pullback g).obj L)
        (g.pullbackSections L.obj ⊤ s) d
        (fun t ↦ (InvertibleSheaf.pullbackSections_fiberι_ne_zero_iff_of_isPullback
          L _ H s t).mpr (hs (τ.unop.left t)))
        (fun t ↦ (H.eulerDegree_fiber_pullback L t).trans (hd (τ.unop.left t))) := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [Subfunctor.toFunctor_map, baseChangeIdealSheafFunctor_map_apply,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Subtype.coe_mk]
  rw [relativeEffectiveCartierDegreeOfSection_val f L s d hs hd]
  exact (L.zeroIdealSheaf_pullbackSections _ s).symm.trans
    (relativeEffectiveCartierDegreeOfSection_val f _ _ d _ _).symm

end Family

/-! ### Sections nonzero on every fibre of a family of curves -/

namespace InvertibleSheaf

variable {S X : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S) {s : Γ(L.obj, ⊤)}
  [∀ y : S, IsIntegral (f.fiber y)]
  (hs : ∀ y : S, (f.fiberι y).pullbackSections L.obj ⊤ s ≠ 0)

include hs

/-- **The zero scheme of a section nonzero on every fibre is a relative effective Cartier
divisor.** On a flat family `f` locally of finite presentation with integral fibres, the zero
scheme of a global section of a line bundle that is nonzero on every residue fibre is a relative
effective Cartier divisor over the base. -/
theorem isRelativeEffectiveCartier_zeroIdealSheaf [Flat f] [LocallyOfFinitePresentation f] :
    (L.zeroIdealSheaf s).IsRelativeEffectiveCartier f := by
  rw [← L.imageIdealSheaf_sectionFunctional]
  exact L.dual.isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono _ _
    fun y ↦ L.mono_pullback_sectionFunctional _ (hs y)

variable [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- **The degree of the zero scheme of a section nonzero on every fibre.** On a smooth proper
family `f` of integral curves, the zero scheme of a global section of a line bundle `L` that is
nonzero on every residue fibre has rank, at a point `y` of the base, the degree of `L` on the
fibre over `y`. -/
theorem finrank_zeroIdealSheaf (y : S) :
    letI := f.fiberOverSpecResidueField y
    (((L.zeroIdealSheaf s).subschemeι ≫ f).finrank y : ℤ) =
      ((InvertibleSheaf.pullback (f.fiberι y)).obj L).eulerDegree (S.residueField y) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have h := L.dual.eulerDegree_fiber_eq_neg_finrank_imageIdealSheaf f (L.sectionFunctional s)
    (fun y ↦ L.mono_pullback_sectionFunctional _ (hs y)) y
  rw [L.imageIdealSheaf_sectionFunctional, L.eulerDegree_fiber_dual] at h
  exact (neg_inj.mp h).symm

/-! #### Line bundles of fibre degree one -/

variable (hL : ∀ y : S, letI := f.fiberOverSpecResidueField y
  ((InvertibleSheaf.pullback (f.fiberι y)).obj L).eulerDegree (S.residueField y) = 1)

include hL

/-- On a smooth proper family of integral curves, the zero scheme of a section nonzero on every
fibre, of a line bundle of degree one on every fibre, maps isomorphically to the base. -/
theorem isIso_subschemeι_zeroIdealSheaf_comp : IsIso ((L.zeroIdealSheaf s).subschemeι ≫ f) :=
  have := SmoothOfRelativeDimension.smooth 1 f
  ((L.isRelativeEffectiveCartier_zeroIdealSheaf f hs).isIso_subschemeι_comp_iff_finrank_eq_one).2
    (funext fun y ↦ by exact_mod_cast (L.finrank_zeroIdealSheaf f hs y).trans (hL y))

/-- **The section cut out by a section of a line bundle of fibre degree one.** Let `f` be a smooth
proper family of integral curves, let `L` be a line bundle of degree one on every fibre of `f`,
and let the global section `s` of `L` be nonzero on every fibre. This is the section `P` of `f`
whose divisor `[P]` is the zero scheme of `s`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.ker_zeroLocusSection`). -/
noncomputable def zeroLocusSection : S ⟶ X :=
  haveI := L.isIso_subschemeι_zeroIdealSheaf_comp f hs hL
  (L.zeroIdealSheaf s).sectionOfIsIso f

/-- The section cut out by a section of a line bundle of fibre degree one is a section of `f`. -/
@[reassoc (attr := simp)]
theorem zeroLocusSection_comp : L.zeroLocusSection f hs hL ≫ f = 𝟙 S := by
  have := L.isIso_subschemeι_zeroIdealSheaf_comp f hs hL
  exact (L.zeroIdealSheaf s).sectionOfIsIso_comp f

/-- The divisor `[P]` of the section `P` cut out by `s` is the zero scheme of `s`. -/
@[simp]
theorem ker_zeroLocusSection : (L.zeroLocusSection f hs hL).ker = L.zeroIdealSheaf s := by
  have := L.isIso_subschemeι_zeroIdealSheaf_comp f hs hL
  exact (L.zeroIdealSheaf s).ker_sectionOfIsIso f

/-- **Uniqueness of the section with a given zero divisor.** A section `P` of `f` is the section
cut out by `s` exactly when its divisor `[P]` is the zero scheme of `s`. -/
theorem eq_zeroLocusSection_iff {P : S ⟶ X} (hP : P ≫ f = 𝟙 S) :
    P = L.zeroLocusSection f hs hL ↔ P.ker = L.zeroIdealSheaf s := by
  have := L.isIso_subschemeι_zeroIdealSheaf_comp f hs hL
  exact (L.zeroIdealSheaf s).eq_sectionOfIsIso_iff f hP

/-- **The degree-one divisor–section correspondence.** Let `f` be a smooth proper family of
integral curves, let `L` be a line bundle of degree one on every fibre of `f`, and let the global
section `s` of `L` be nonzero on every fibre. Then the zero scheme of `s` is the divisor `[P]` of a
unique section `P` of `f`. -/
theorem existsUnique_comp_eq_id_and_ker_eq_zeroIdealSheaf :
    ∃! P : S ⟶ X, P ≫ f = 𝟙 S ∧ P.ker = L.zeroIdealSheaf s :=
  ⟨L.zeroLocusSection f hs hL, ⟨L.zeroLocusSection_comp f hs hL, L.ker_zeroLocusSection f hs hL⟩,
    fun _ hP ↦ (L.eq_zeroLocusSection_iff f hs hL hP.1).2 hP.2⟩

/-- Two sections with the same zero scheme cut out the same section of `f`. -/
theorem zeroLocusSection_congr {t : Γ(L.obj, ⊤)}
    (ht : ∀ y : S, (f.fiberι y).pullbackSections L.obj ⊤ t ≠ 0)
    (h : L.zeroIdealSheaf s = L.zeroIdealSheaf t) :
    L.zeroLocusSection f hs hL = L.zeroLocusSection f ht hL :=
  (L.eq_zeroLocusSection_iff f ht hL (L.zeroLocusSection_comp f hs hL)).2 <| by
    rw [L.ker_zeroLocusSection f hs hL, h]

/-- **The degree-one divisor–section correspondence commutes with base change.** Let `f` be a
smooth proper family of integral curves, `L` a line bundle of degree one on every fibre of `f` and
`s` a global section of `L` nonzero on every fibre. For a pullback square with top map
`g : X' ⟶ X` over `t : S' ⟶ S`, the section cut out by the pullback of `s` to the pullback of `L`
is the base change of the section cut out by `s`. -/
theorem zeroLocusSection_comp_of_isPullback {S' X' : Scheme.{u}} {f' : X' ⟶ S'} [IsProper f']
    [SmoothOfRelativeDimension 1 f'] [∀ y : S', IsIntegral (f'.fiber y)] {g : X' ⟶ X}
    {t : S' ⟶ S} (H : IsPullback g f' f t)
    (hs' : ∀ y : S', (f'.fiberι y).pullbackSections ((InvertibleSheaf.pullback g).obj L).obj ⊤
      (g.pullbackSections L.obj ⊤ s) ≠ 0)
    (hL' : ∀ y : S', letI := f'.fiberOverSpecResidueField y
      ((InvertibleSheaf.pullback (f'.fiberι y)).obj
        ((InvertibleSheaf.pullback g).obj L)).eulerDegree (S'.residueField y) = 1) :
    ((InvertibleSheaf.pullback g).obj L).zeroLocusSection f' hs' hL' ≫ g =
      t ≫ L.zeroLocusSection f hs hL := by
  let P := L.zeroLocusSection f hs hL
  have hP : P ≫ f = 𝟙 S := L.zeroLocusSection_comp f hs hL
  have := P.isClosedImmersion_of_comp_eq_id hP
  let P' := H.lift (t ≫ P) (𝟙 S') (by rw [Category.assoc, hP, Category.comp_id, Category.id_comp])
  have hP' : P' ≫ f' = 𝟙 S' := H.lift_snd _ _ _
  have hP'g : P' ≫ g = t ≫ P := H.lift_fst _ _ _
  let L' := (InvertibleSheaf.pullback g).obj L
  suffices L'.zeroLocusSection f' hs' hL' = P' by rw [this, hP'g]
  refine ((L'.eq_zeroLocusSection_iff f' hs' hL' hP').2 ?_).symm
  rw [H.ker_eq_comap_of_comp_eq_id hP hP' hP'g, L.ker_zeroLocusSection f hs hL,
    L.zeroIdealSheaf_pullbackSections]

end InvertibleSheaf

end TauCeti.AlgebraicGeometry
