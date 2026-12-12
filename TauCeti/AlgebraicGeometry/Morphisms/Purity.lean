/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.FiniteEtale.BranchPurity
import TauCeti.AlgebraicGeometry.Morphisms.BranchLocus
import TauCeti.AlgebraicGeometry.Morphisms.ElementaryEtale.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Ramification
import TauCeti.AlgebraicGeometry.Morphisms.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Purity of the branch locus for morphisms of schemes

Let `f : X ⟶ Y` be locally of finite type over a locally Noetherian scheme `Y`, and let `x : X`
be a point at which `f` is quasi-finite, the local ring `𝒪_{X,x}` is a normal domain and the
local ring `𝒪_{Y,f x}` is a regular local ring of dimension `d ≥ 1`, at most that of `𝒪_{X,x}`.
If `f` is unramified at every codimension-one generization of `x`, then `f` is étale on an open
neighbourhood of `x`. This is purity of the branch locus (Stacks, Lemma 58.21.4 (0BMB); SGA 1,
Exposé X, Théorème 3.1), stated here for the stalk forms of "unramified" and "étale at `x`".
No global finiteness, dominance, normality or regularity is imposed.

The local input is purity for regular local rings (Stacks, Lemma 58.21.3 (0BMA)), proved in every
dimension at least two by `TauCeti.IsLocalRing.purityHolds_of_isRegularLocalRing`: every finite
étale cover of the punctured spectrum of a regular local ring of dimension at least two extends
across the closed point. Every localization of a regular local ring at a prime is again regular,
so purity holds at every prime of height at least two of the target stalk.

The same statement holds with the Stacks Project's pointwise notions, which only ask `f` to be
locally of finite type near `x` and unramified on neighbourhoods of the codimension-one
generizations: restricting `f` to an open neighbourhood of `x` on which it is locally of finite
type reduces it to the stalk form. Through the comparison of the stalks of `Spec S ⟶ Spec R` with
the localizations of `S` and `R`, the stalk form also gives the affine statement for a finite type
algebra `S` over a Noetherian ring `R` at a prime `q` of `S`, with unramifiedness at the primes of
height one contained in `q`.

The finite-stalk version applies purity for finite normal algebras over the target stalk
(`TauCeti.Algebra.etale_of_isUnramifiedAt_height_eq_one`). The target stalk having
dimension at most that of the source stalk makes the finite stalk map injective, hence its
normal-domain target is torsion free. The general case uses an elementary étale neighbourhood
isolating the chosen point (`AlgebraicGeometry.Scheme.Hom.exists_etale_square_finite_stalkMap`,
Stacks 02LK): its finite horizontal map has a singleton fibre, so its stalk map really is finite.
Étale invariance transports normality, regularity, dimension and the codimension-one unramifiedness
hypothesis to this local model.

Under the global hypotheses of SGA 1, Exposé X, Théorème 3.1, purity of the branch locus becomes a
statement about loci. Let `f : X ⟶ Y` be a dominant morphism of integral schemes, locally of
finite type and locally quasi-finite, with `X` normal and `Y` regular, and suppose the
ramification locus of `f` is not all of `X`. Then every point `z` of the ramification locus with
no proper generization in it has `dim 𝒪_{X,z} = 1`: as the locus is closed and misses the
generic point, `dim 𝒪_{X,z} ≥ 1`, and if it were at least two, every codimension-one
generization of `z` would be unramified, so purity of the branch locus would make `f` étale at
`z`. Since `dim 𝒪_{X,z} = dim 𝒪_{Y,f z}` for such morphisms, the maximal points of the branch locus
have codimension one as well. Every ramified point generizes to such a maximal one, so the
ramification locus is the union of the closures of its codimension-one points. So is the branch
locus when it is closed, for instance when `f` is a closed map such as a finite morphism: the
branch locus is then empty or of pure codimension one. The hypothesis on the ramification locus
cannot be dropped: the relative Frobenius of the affine line in characteristic `p` is ramified
everywhere. As a global consequence, such a morphism, unramified at the generic point of `X`, is
étale as soon as it is unramified at every point of codimension one, since a ramified point would
generize to a maximal one, of codimension one.

## Main results

* `Scheme.Hom.exists_etale_of_finite_stalkMap`: purity of the branch locus at `x` when the stalk
  map is finite.
* `Scheme.Hom.exists_etale_of_formallyUnramified_stalk_codimOne`: purity of the branch locus at
  `x` (Stacks, Lemma 58.21.4 (0BMB)), in stalk form.
* `Scheme.Hom.etaleAt_of_unramifiedAt_codimOne`: the same with Stacks' pointwise notions of
  quasi-finite and unramified at a point.
* `TauCeti.Algebra.isEtaleAt_of_isUnramifiedAt_height_eq_one`: the affine form, for a finite type
  algebra over a Noetherian ring.
* `Scheme.Hom.ringKrullDim_stalk_eq_one_of_maximal_ramificationLocus`,
  `Scheme.Hom.ringKrullDim_stalk_eq_one_of_maximal_branchLocus`: the maximal points of the
  ramification and branch loci have codimension one (SGA 1, Exposé X, Théorème 3.1).
* `Scheme.Hom.mem_ramificationLocus_iff_exists_codimensionOnePoint`,
  `Scheme.Hom.mem_branchLocus_iff_exists_codimensionOnePoint`: the ramification locus, and a
  closed branch locus (for instance of a finite morphism), have pure codimension one.
* `Scheme.Hom.etale_iff_formallyUnramified_stalk_codimOne`: a dominant, locally finite type,
  locally quasi-finite morphism from a normal integral scheme to a regular scheme, unramified at
  the generic point, is étale iff it is unramified at every point of codimension one.
* `Scheme.Hom.etale_of_etaleAt_codimOne`: the same criterion for a morphism étale on a
  neighbourhood of the generic point of `X`, for instance a finite generically étale cover.

## References

* [The Stacks Project, Lemma 58.21.4](https://stacks.math.columbia.edu/tag/0BMB), purity of the
  branch locus.
* [The Stacks Project, Lemma 58.21.3](https://stacks.math.columbia.edu/tag/0BMA), purity for
  regular local rings.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé X, Théorème 3.1.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- Purity of the branch locus at a point where the stalk map is finite: if `f` is locally of
finite presentation, `𝒪_{X,x}` is a normal domain, `𝒪_{Y,f x}` is a regular local ring of positive
dimension at most that of `𝒪_{X,x}`, and `f` is unramified at every codimension-one generization
of `x`, then `f` is étale on an open neighbourhood of `x`. -/
theorem exists_etale_of_finite_stalkMap (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (x : X) [IsDomain (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)] [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    (hfin : (f.stalkMap x).hom.Finite)
    (hdim : ringKrullDim (Y.presheaf.stalk (f x)) ≤ ringKrullDim (X.presheaf.stalk x))
    (hpos : 1 ≤ ringKrullDim (Y.presheaf.stalk (f x)))
    (hunram : ∀ z : X, z ⤳ x → ringKrullDim (X.presheaf.stalk z) = 1 →
      (f.stalkMap z).hom.FormallyUnramified) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.Finite (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := hfin
  have hinj := (f.stalkMap x).hom.injective_of_isIntegral_of_ringKrullDim_le
    hfin.to_isIntegral hdim
  have : Module.IsTorsionFree (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hA : ¬IsField (Y.presheaf.stalk (f x)) := fun h ↦
    absurd (ringKrullDim_eq_zero_of_isField h ▸ hpos) (by decide)
  have het := TauCeti.Algebra.etale_of_isUnramifiedAt_height_eq_one
    (A := Y.presheaf.stalk (f x)) (B := X.presheaf.stalk x) hA
    (fun q _ ↦ TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed _ q)
    ((f.formallyUnramified_stalk_codimOne_iff_isUnramifiedAt x).mp hunram)
  exact (f.etaleAt_iff_stalkMap x).mpr
    ⟨RingHom.flat_algebraMap_iff.mpr inferInstance,
      RingHom.formallyUnramified_algebraMap.mpr inferInstance⟩

/-- **Purity of the branch locus.** Let `f : X ⟶ Y` be locally of finite type over a locally
Noetherian scheme, and `x : X` a point at which `f` is quasi-finite, `𝒪_{X,x}` is a normal domain
and `𝒪_{Y,f x}` is a regular local ring of dimension `d ≥ 1`, at most the dimension of `𝒪_{X,x}`.
If the stalk map of `f` is formally unramified at every codimension-one generization of `x`, then
`f` is étale on an open neighbourhood of `x`. -/
@[stacks 0BMB]
theorem exists_etale_of_formallyUnramified_stalk_codimOne (f : X ⟶ Y)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] (x : X)
    [IsDomain (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)]
    [IsRegularLocalRing (Y.presheaf.stalk (f x))] (hx : f.QuasiFiniteAt x)
    (hdim : ringKrullDim (Y.presheaf.stalk (f x)) ≤ ringKrullDim (X.presheaf.stalk x))
    (hpos : 1 ≤ ringKrullDim (Y.presheaf.stalk (f x)))
    (hunram : ∀ z : X, z ⤳ x → ringKrullDim (X.presheaf.stalk z) = 1 →
      (f.stalkMap z).hom.FormallyUnramified) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  -- Pass to an étale-local model in which the stalk map is finite.
  obtain ⟨X', Y', e, b, f', x', _, _, rfl, hw, _, hfin, hiff⟩ :=
    f.exists_etale_square_finite_stalkMap hx
  rw [hiff]
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have hbx : b (f' x') = f (e x') := by
    rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply]
  -- Normality, regularity and dimension of the stalks are unchanged by the étale maps.
  obtain ⟨_, _⟩ := (e.isDomain_and_isIntegrallyClosed_stalk_iff_of_etale x').mp
    ⟨inferInstance, inferInstance⟩
  have : IsRegularLocalRing (Y.presheaf.stalk (b (f' x'))) := by
    rw [hbx]
    infer_instance
  have : IsRegularLocalRing (Y'.presheaf.stalk (f' x')) :=
    (b.isRegularLocalRing_stalk_iff_of_flat_of_formallyUnramified (f' x')).mp ‹_›
  have hYdim : ringKrullDim (Y'.presheaf.stalk (f' x')) =
      ringKrullDim (Y.presheaf.stalk (f (e x'))) := by
    rw [← b.ringKrullDim_stalk_eq_of_etale (f' x'), hbx]
  have hXdim := e.ringKrullDim_stalk_eq_of_etale x'
  exact f'.exists_etale_of_finite_stalkMap x' hfin
    (by rw [hYdim, ← hXdim]; exact hdim) (hYdim ▸ hpos)
    ((formallyUnramified_stalk_codimOne_iff_of_etale_square f f' e b hw x').mp hunram)

/-- **Purity of the branch locus with Stacks' pointwise notions.** Let `f : X ⟶ Y` be a morphism
to a locally Noetherian scheme, quasi-finite at `x` in the sense of the Stacks Project (locally of
finite type on an open neighbourhood of `x`, and `f.QuasiFiniteAt x`), with `𝒪_{X,x}` a normal
domain and `𝒪_{Y,f x}` a regular local ring of dimension `d ≥ 1`, at most the dimension of
`𝒪_{X,x}`. If `f` is unramified, in the sense of Stacks, Definition 29.36.1 (02G4), at every
codimension-one generization of `x`, then `f` is étale on an open neighbourhood of `x`. Unlike
`exists_etale_of_formallyUnramified_stalk_codimOne`, `f` need not be locally of finite type away
from `x`. -/
@[stacks 0BMB "Stacks form"]
theorem etaleAt_of_unramifiedAt_codimOne (f : X ⟶ Y) [IsLocallyNoetherian Y]
    (x : X) [IsDomain (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)]
    [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    (hx : (∃ W : X.Opens, x ∈ W ∧ LocallyOfFiniteType (W.ι ≫ f)) ∧ f.QuasiFiniteAt x)
    (hdim : ringKrullDim (Y.presheaf.stalk (f x)) ≤ ringKrullDim (X.presheaf.stalk x))
    (hpos : 1 ≤ ringKrullDim (Y.presheaf.stalk (f x)))
    (hunram : ∀ z : X, z ⤳ x → ringKrullDim (X.presheaf.stalk z) = 1 →
      ∃ U : X.Opens, z ∈ U ∧ LocallyOfFiniteType (U.ι ≫ f) ∧ FormallyUnramified (U.ι ≫ f)) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  obtain ⟨⟨W, hxW, _⟩, hqf⟩ := hx
  -- Restrict `f` to the open `W` on which it is locally of finite type; the local rings of `W`
  -- are those of `X`.
  have hWdim (z : W) : ringKrullDim (W.toScheme.presheaf.stalk z) =
      ringKrullDim (X.presheaf.stalk z.val) :=
    ringKrullDim_eq_of_ringEquiv (W.stalkIso z).commRingCatIsoToRingEquiv
  obtain ⟨_, _⟩ := (W.ι.isDomain_and_isIntegrallyClosed_stalk_iff_of_etale ⟨x, hxW⟩).mp
    ⟨‹_›, ‹_›⟩
  have : IsRegularLocalRing (Y.presheaf.stalk ((W.ι ≫ f) ⟨x, hxW⟩)) := ‹_›
  -- Unramifiedness on a neighbourhood of a generization gives the stalk form on `W`.
  have hunramW (z : W) (hz : z ⤳ ⟨x, hxW⟩)
      (hzdim : ringKrullDim (W.toScheme.presheaf.stalk z) = 1) :
      ((W.ι ≫ f).stalkMap z).hom.FormallyUnramified := by
    rw [RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff W.ι f z]
    obtain ⟨V, hzV, _, _⟩ := hunram z.val (hz.map W.ι.continuous) (by rw [← hWdim]; exact hzdim)
    exact formallyUnramified_stalkMap_of_isOpenImmersion_comp f V.ι ⟨z.val, hzV⟩
  obtain ⟨U, hxU, hU⟩ := (W.ι ≫ f).exists_etale_of_formallyUnramified_stalk_codimOne
    ⟨x, hxW⟩ ((RingHom.QuasiFinite.respectsIso.stalkMap_comp_isOpenImmersion_iff W.ι f _).mpr hqf)
    (by rw [hWdim]; exact hdim) hpos hunramW
  refine ⟨W.ι ''ᵁ U, ⟨⟨x, hxW⟩, hxU, rfl⟩, ?_⟩
  rw [← W.ι.isoImage_inv_ι U, Category.assoc, Category.assoc]
  infer_instance

variable (f : X ⟶ Y)

/-- **Purity of the ramification locus.** Let `f : X ⟶ Y` be a dominant morphism of integral
schemes, locally of finite type over a locally Noetherian scheme, whose ramification locus is not
all of `X`. Let `z` be a point of the ramification locus with no proper generization in it, at
which `f` is quasi-finite, `𝒪_{X,z}` is integrally closed and `𝒪_{Y,f z}` is a regular local ring.
Then `𝒪_{X,z}` has dimension one. -/
@[stacks 0BMB "consequence: the maximal points of the ramification locus have codimension one;
SGA 1, Exposé X, Théorème 3.1"]
theorem ringKrullDim_stalk_eq_one_of_maximal_ramificationLocus
    [IsLocallyNoetherian Y] [IsIntegral X] [IsIntegral Y] [IsDominant f] [LocallyOfFiniteType f]
    (hR : f.ramificationLocus ≠ Set.univ) {z : X} (hz : z ∈ f.ramificationLocus)
    (hmax : ∀ z' ∈ f.ramificationLocus, z' ⤳ z → z' = z) (hqf : f.QuasiFiniteAt z)
    [IsIntegrallyClosed (X.presheaf.stalk z)] [IsRegularLocalRing (Y.presheaf.stalk (f z))] :
    ringKrullDim (X.presheaf.stalk z) = 1 := by
  have hclosed := f.isClosed_ramificationLocus
  -- The ramification locus is closed and proper, so it misses the generic point of `X`. Hence
  -- `z` has a proper generization, and `𝒪_{X,z}` has positive dimension.
  have hgen : ¬IsMax z := fun h ↦ hR <| Set.eq_univ_of_forall fun x ↦
    (genericPoint_specializes x).mem_closed hclosed <|
      ((Scheme.le_iff_specializes).mp
        (h ((Scheme.le_iff_specializes).mpr (genericPoint_specializes z)))).mem_closed
        hclosed hz
  have h₁ : 1 ≤ ringKrullDim (X.presheaf.stalk z) := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact mod_cast Order.one_le_iff_ne_zero.mpr (Order.coheight_eq_zero.not.mpr hgen)
  have hdim := f.ringKrullDim_stalk_eq_of_quasiFiniteAt hqf
  refine le_antisymm (not_lt.mp fun h₂ ↦ ?_) h₁
  -- In dimension at least two, every codimension-one generization of `z` is a proper
  -- generization, hence unramified, and purity of the branch locus makes `f` étale at `z`.
  obtain ⟨U, hzU, hU⟩ := f.exists_etale_of_formallyUnramified_stalk_codimOne z hqf
    hdim.ge (hdim ▸ h₁) fun x hxz hx ↦ not_not.mp fun hxR ↦ by
      rw [hmax x (mem_ramificationLocus_iff.mpr hxR) hxz] at hx
      exact h₂.ne' hx
  exact mem_nonEtaleLocus_iff.mp (f.ramificationLocus_subset_nonEtaleLocus hz) ⟨U, hzU, hU⟩

/-- **Purity of the branch locus as a locus.** Let `f : X ⟶ Y` be a dominant morphism of integral
schemes, locally of finite type and locally quasi-finite over a locally Noetherian scheme, with
`X` normal, whose ramification locus is not all of `X`. Let `y` be a point of the branch locus
with no proper generization in it, at which `𝒪_{Y,y}` is a regular local ring. Then `𝒪_{Y,y}` has
dimension one. -/
@[stacks 0BMB "consequence: the maximal points of the branch locus have codimension one;
SGA 1, Exposé X, Théorème 3.1"]
theorem ringKrullDim_stalk_eq_one_of_maximal_branchLocus
    [IsLocallyNoetherian Y] [IsIntegral X] [IsIntegral Y] [IsDominant f] [LocallyOfFiniteType f]
    [LocallyQuasiFinite f] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    (hR : f.ramificationLocus ≠ Set.univ) {y : Y} (hy : y ∈ f.branchLocus)
    (hmax : ∀ y' ∈ f.branchLocus, y' ⤳ y → y' = y) [IsRegularLocalRing (Y.presheaf.stalk y)] :
    ringKrullDim (Y.presheaf.stalk y) = 1 := by
  obtain ⟨x, hx, hxy⟩ := mem_branchLocus_iff.mp hy
  obtain ⟨z, hz, -, rfl, hzmax⟩ :=
    f.exists_maximal_ramificationLocus_over_of_maximal_branchLocus hmax hx hxy
  rw [← f.ringKrullDim_stalk_eq_of_quasiFiniteAt (f.quasiFiniteAt z)]
  exact f.ringKrullDim_stalk_eq_one_of_maximal_ramificationLocus hR hz hzmax (f.quasiFiniteAt z)

/-- **The ramification locus has pure codimension one.** Let `f : X ⟶ Y` be a dominant morphism,
locally of finite type and locally quasi-finite, from a normal integral scheme to a regular
scheme, whose ramification locus is not all of `X`. Then a point of `X` is ramified exactly when
it is a specialization of a ramified point of codimension one: the closed ramification locus is
the union of the closures of its codimension-one points. -/
theorem mem_ramificationLocus_iff_exists_codimensionOnePoint
    [IsIntegral X] [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (hR : f.ramificationLocus ≠ Set.univ) {x : X} :
    x ∈ f.ramificationLocus ↔ ∃ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint X,
      (p : X) ∈ f.ramificationLocus ∧ (p : X) ⤳ x := by
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp, hpx⟩ ↦ hpx.mem_closed f.isClosed_ramificationLocus hp⟩
  have := f.irreducibleSpace_of_isDominant
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  -- A ramified point generizes to a maximal ramified point, which has codimension one by purity.
  obtain ⟨z, hz, hzx, hzmax⟩ := f.exists_maximal_ramificationLocus_specializes hx
  have h := f.ringKrullDim_stalk_eq_one_of_maximal_ramificationLocus hR hz hzmax
    (f.quasiFiniteAt z)
  rw [ringKrullDim_stalk_eq_coheight] at h
  exact ⟨⟨z, mod_cast h⟩, hz, hzx⟩

/-- **Branch points generize from codimension-one branch points.** Let `f : X ⟶ Y` be a dominant
morphism, locally of finite type and locally quasi-finite, from a normal integral scheme to a
regular scheme, whose ramification locus is not all of `X`. Then every point of the branch locus
is a specialization of a point of the branch locus of codimension one. No closedness of the
branch locus is needed; `mem_branchLocus_iff_exists_codimensionOnePoint` adds the converse when
the branch locus is closed. -/
theorem exists_codimensionOnePoint_of_mem_branchLocus
    [IsIntegral X] [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (hR : f.ramificationLocus ≠ Set.univ) {y : Y} (hy : y ∈ f.branchLocus) :
    ∃ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y,
      (p : Y) ∈ f.branchLocus ∧ (p : Y) ⤳ y := by
  have := f.irreducibleSpace_of_isDominant
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  -- Lift `y` to a ramified point, generize it to a codimension-one ramified point and push it
  -- forward: a quasi-finite dominant morphism preserves the dimension of local rings.
  obtain ⟨x, hx, rfl⟩ := mem_branchLocus_iff.mp hy
  obtain ⟨p, hp, hpx⟩ := (f.mem_ramificationLocus_iff_exists_codimensionOnePoint hR).mp hx
  have h := f.ringKrullDim_stalk_eq_of_quasiFiniteAt (f.quasiFiniteAt p.val)
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, p.property] at h
  exact ⟨⟨f p, mod_cast h.symm⟩, mem_branchLocus_iff.mpr ⟨p, hp, rfl⟩, hpx.map f.continuous⟩

/-- **The branch locus has pure codimension one.** Let `f : X ⟶ Y` be a dominant morphism, locally
of finite type and locally quasi-finite, from a normal integral scheme to a regular scheme, whose
ramification locus is not all of `X` and whose branch locus is closed (for instance, `f` is a
closed map, see `isClosed_branchLocus_of_isClosedMap`, or finite, see `isClosed_branchLocus`).
Then a point of `Y` lies in the branch locus exactly when it is a specialization of a branch point
of codimension one: the branch locus is empty or of pure codimension one. -/
theorem mem_branchLocus_iff_exists_codimensionOnePoint
    [IsIntegral X] [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (hB : IsClosed f.branchLocus) (hR : f.ramificationLocus ≠ Set.univ) {y : Y} :
    y ∈ f.branchLocus ↔ ∃ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y,
      (p : Y) ∈ f.branchLocus ∧ (p : Y) ⤳ y :=
  ⟨f.exists_codimensionOnePoint_of_mem_branchLocus hR,
    fun ⟨_, hp, hpy⟩ ↦ hpy.mem_closed hB hp⟩

/-- **Étaleness is detected in codimension one.** Let `f : X ⟶ Y` be a dominant morphism, locally
of finite type and locally quasi-finite, from a normal integral scheme to a regular scheme,
unramified at the generic point of `X` (equivalently, étale on a neighbourhood of it, or separable
on function fields). Then `f` is étale iff its stalk map is formally unramified at every point of
`X` whose local ring has dimension one. Finite dominant morphisms are an instance. -/
theorem etale_iff_formallyUnramified_stalk_codimOne
    [IsIntegral X] [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (hgen : (f.stalkMap (genericPoint X)).hom.FormallyUnramified) :
    Etale f ↔ ∀ x : X, ringKrullDim (X.presheaf.stalk x) = 1 →
      (f.stalkMap x).hom.FormallyUnramified := by
  have := f.irreducibleSpace_of_isDominant
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  rw [← nonEtaleLocus_eq_empty_iff, ← ramificationLocus_eq_nonEtaleLocus]
  refine ⟨fun h x _ ↦ not_not.mp fun hx ↦ (h ▸ mem_ramificationLocus_iff.mpr hx :
    x ∈ (∅ : Set X)), fun h ↦ ?_⟩
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  -- A ramified point generizes to a maximal one, which has local dimension one by purity.
  obtain ⟨z, hz, -, hzmax⟩ := f.exists_maximal_ramificationLocus_specializes hx
  have hR : f.ramificationLocus ≠ Set.univ := fun hR ↦
    mem_ramificationLocus_iff.mp (hR ▸ Set.mem_univ (genericPoint X)) hgen
  exact mem_ramificationLocus_iff.mp hz (h z
    (f.ringKrullDim_stalk_eq_one_of_maximal_ramificationLocus hR hz hzmax (f.quasiFiniteAt z)))

/-- **Purity for generically étale covers.** Let `f : X ⟶ Y` be a dominant morphism, locally of
finite type and locally quasi-finite (for instance finite), from a normal integral scheme to a
regular scheme, which is étale on an open neighbourhood of the generic point of `X`; by
`etaleAt_genericPoint_iff_isSeparable_functionField` this says that the extension of function
fields is separable. Then `f` is étale iff its stalk map is formally unramified at every point of
`X` whose local ring has dimension one. Generic étaleness cannot be dropped: for the purely
inseparable extension `Spec 𝔽_p(t^{1/p}) ⟶ Spec 𝔽_p(t)` the right-hand side holds vacuously and
`f` is not étale. -/
theorem etale_of_etaleAt_codimOne
    [IsIntegral X] [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (hgen : ∃ U : X.Opens, genericPoint X ∈ U ∧ Etale (U.ι ≫ f)) :
    Etale f ↔ ∀ x : X, ringKrullDim (X.presheaf.stalk x) = 1 →
      (f.stalkMap x).hom.FormallyUnramified :=
  let ⟨U, hU, _⟩ := hgen
  f.etale_iff_formallyUnramified_stalk_codimOne
    (f.formallyUnramified_stalkMap_of_isOpenImmersion_comp U.ι ⟨genericPoint X, hU⟩)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.Algebra

open _root_.AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- **Purity of the branch locus for finite type algebras.** Let `S` be a finite type algebra over
a Noetherian ring `R` and `q` a prime of `S` at which `S` is quasi-finite over `R`, with `S_q` a
normal domain and `R_p` a regular local ring, where `p = q ∩ R`, of height `d ≥ 1` at most that of
`q`. If `S` is unramified over `R` at every prime `q' ≤ q` of height one, then `S` is étale over
`R` at `q`. -/
@[stacks 0BMB "affine form"]
theorem isEtaleAt_of_isUnramifiedAt_height_eq_one [IsNoetherianRing R]
    [Algebra.FiniteType R S] (q : Ideal S) [q.IsPrime] [IsDomain (Localization.AtPrime q)]
    [IsIntegrallyClosed (Localization.AtPrime q)]
    [IsRegularLocalRing (Localization.AtPrime (q.under R))] (hqf : Algebra.QuasiFiniteAt R q)
    (hdim : (q.under R).height ≤ q.height) (hpos : 1 ≤ (q.under R).height)
    (hunram : ∀ (q' : Ideal S) [q'.IsPrime], q' ≤ q → q'.height = 1 →
      Algebra.IsUnramifiedAt R q') :
    Algebra.IsEtaleAt R q := by
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have : LocallyOfFiniteType f :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr ‹_›)
  have hdimSpec (T : CommRingCat.{u}) (z : Spec T) :
      ringKrullDim ((Spec T).presheaf.stalk z) = z.asIdeal.height := by
    rw [ringKrullDim_stalk_eq_coheight, idealHeight_eq_coheight]
  let x : Spec (.of S) := ⟨q, ‹_›⟩
  let e := (Spec.stalkIso (.of S) x).commRingCatIsoToRingEquiv
  have : IsDomain ((Spec (.of S)).presheaf.stalk x) := e.toMulEquiv.isDomain _
  have : IsIntegrallyClosed ((Spec (.of S)).presheaf.stalk x) := .of_equiv e.symm
  have : IsRegularLocalRing ((Spec (.of R)).presheaf.stalk (f x)) :=
    (AlgebraicGeometry.isRegularLocalRing_stalk_Spec_iff _ _).mpr ‹_›
  -- The generizations of `x` are the primes contained in `q`.
  have hunram' (z : Spec (.of S)) (hz : z ⤳ x)
      (hzdim : ringKrullDim ((Spec (.of S)).presheaf.stalk z) = 1) :
      (f.stalkMap z).hom.FormallyUnramified := by
    rw [hdimSpec] at hzdim
    have := z.isPrime
    exact (formallyUnramified_stalkMap_specMap_iff z).mpr <| hunram z.asIdeal
      ((PrimeSpectrum.le_iff_specializes z x).mpr hz) (mod_cast hzdim)
  obtain ⟨U, hxU, hU⟩ := f.exists_etale_of_formallyUnramified_stalk_codimOne x
    ((Scheme.Hom.quasiFiniteAt_spec_iff x).mpr hqf)
    (by rw [hdimSpec, hdimSpec]; exact_mod_cast hdim) (by rw [hdimSpec]; exact_mod_cast hpos)
    hunram'
  exact (Scheme.Hom.etaleAt_spec_iff x).mp ⟨U, hxU, hU⟩

end TauCeti.Algebra
