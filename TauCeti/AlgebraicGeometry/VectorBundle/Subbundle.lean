/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.JacobsonSpace
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.RingTheory.Flat.Reduced.ConstantRank
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Intersections of subbundles over a reduced Jacobson scheme

A quasi-coherent submodule `N` of a quasi-coherent `𝒪_X`-module `M` is given by its sections over
the affine opens of `X` (`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData`). It is
**locally split** (`AffineSubmoduleData.IsLocallySplit`) when over every affine open `U` its
sections form a direct summand of `Γ(M, U)`. When `M` is finite locally free, a locally split
submodule is a subbundle: both `N` and the quotient `M / N` are finite locally free
(`AffineSubmoduleData.isFiniteLocallyFree_sheaf`); in fact the locally split submodules are exactly
those with finite locally free quotient
(`AffineSubmoduleData.isLocallySplit_iff_isFiniteLocallyFree_quotient`).

Let `X` be a reduced scheme which is a Jacobson space, for instance a reduced scheme locally of
finite type over a field (Mathlib's `LocallyOfFiniteType.jacobsonSpace`), and let `E₁, E₂` be
subbundles of a finite locally free sheaf `E`, determined by `D₁, D₂ : E.AffineSubmoduleData`. If
the fibres of `E₁` and `E₂` at every closed point `x` meet in a subspace of dimension `a(x)`, for a
locally constant function `a`, then the intersection `E₁ ∩ E₂`, the quasi-coherent submodule
determined by `D₁ ⊓ D₂`, is again a subbundle
(`AffineSubmoduleData.isLocallySplit_inf_of_finrank_eq`), finite locally free of rank `a`
(`AffineSubmoduleData.rank_sheaf_inf_apply`), whose fibres are the intersections of the
fibres of `E₁` and `E₂` (`AffineSubmoduleData.baseChange_submodule_inf`); more generally its
formation commutes with every extension of scalars on an affine open.

Fibres are computed in affine charts: the fibre of `E₁` in `E` at a point `x` of an affine open
`U` is the extension of scalars `κ(p) ⊗ Γ(E₁, U)` to the residue field at the prime `p` of
`Γ(X, U)` corresponding to `x`, viewed inside `κ(p) ⊗ Γ(E, U)`. Over each affine open the theorem
is `Submodule.isComplemented_inf_of_isLocallyConstant` applied to the coordinate ring, which is
reduced and Jacobson; the closed points of `X` lying in `U` are the maximal ideals of `Γ(X, U)`.

The reduced hypothesis cannot be dropped. Over the dual numbers `k[ε]`, the lines spanned by
`(1, 0)` and `(1, ε)` in `k[ε]²` are direct summands whose fibres at the unique point meet in a
line, but their intersection, spanned by `(ε, 0)`, is not a direct summand.

## Main declarations

* `AffineSubmoduleData.IsLocallySplit`: the submodule is a direct summand over every affine open.
* `AffineSubmoduleData.FinrankFiberInfEq`: the fibres of two submodules at the closed points in an
  affine open meet in subspaces of prescribed dimension.
* `AffineSubmoduleData.isFiniteLocallyFree_sheaf`: a locally split submodule of a finite locally
  free sheaf is finite locally free.
* `AffineSubmoduleData.isLocallySplit_iff_isFiniteLocallyFree_quotient`: a submodule of a finite
  locally free sheaf is locally split if and only if the quotient is finite locally free.
* `AffineSubmoduleData.isLocallySplit_inf_of_finrank_eq`: **intersection of subbundles**: over a
  reduced Jacobson scheme, two subbundles whose fibres at closed points meet in subspaces of
  locally constant dimension intersect in a subbundle, and
  `AffineSubmoduleData.isFiniteLocallyFree_sheaf_inf`: this intersection is finite locally free.
* `AffineSubmoduleData.rank_sheaf_inf_apply`: this intersection has rank `a`.
* `AffineSubmoduleData.baseChange_submodule_inf`, `AffineSubmoduleData.rankAtStalk_submodule_inf`:
  on an affine open, its fibres are the intersections of the fibres, and its rank at each prime
  is the fibre dimension.

## References

* C. Breuil, E. Hellmann, B. Schraen, *A local model for the trianguline variety and applications*,
  Publ. Math. IHÉS 130 (2019), Lemma 2.2.2.
-/

public section

open Module

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

universe u

variable {X : Scheme.{u}} {M : X.Modules}

/-- A family of submodules over affine opens is **locally split** when over every affine open `U`
its submodule is a direct summand of the sections `Γ(M, U)`. A locally split submodule of a
finite locally free sheaf is a subbundle: it is finite locally free
(`AffineSubmoduleData.isFiniteLocallyFree_sheaf`), and so is the quotient; conversely a
submodule with finite locally free quotient is locally split
(`AffineSubmoduleData.isLocallySplit_iff_isFiniteLocallyFree_quotient`). -/
def IsLocallySplit (D : M.AffineSubmoduleData) : Prop :=
  ∀ U : X.affineOpens, IsComplemented (D.submodule U)

/-- Unfolds `AffineSubmoduleData.IsLocallySplit`: the submodule is a direct summand over every
affine open. -/
theorem isLocallySplit_iff {D : M.AffineSubmoduleData} :
    D.IsLocallySplit ↔ ∀ U : X.affineOpens, IsComplemented (D.submodule U) :=
  Iff.rfl

/-- The fibres of `D₁` and `D₂` at every closed point `x` of `X` lying in the affine open `U` meet
in a subspace of dimension `a x`. The fibre of `D` at `x` is computed in the chart `U`, as the
extension of scalars of `D.submodule U` to the residue field at the prime of `Γ(X, U)`
corresponding to `x`. -/
def FinrankFiberInfEq (D₁ D₂ : M.AffineSubmoduleData) (a : X → ℕ) (U : X.affineOpens) :
    Prop :=
  ∀ x : U.val, IsClosed {(x : X)} →
    finrank (U.property.primeIdealOf x).asIdeal.ResidueField
      ↥((D₁.submodule U).baseChange (U.property.primeIdealOf x).asIdeal.ResidueField ⊓
        (D₂.submodule U).baseChange (U.property.primeIdealOf x).asIdeal.ResidueField) = a x

/-- Unfolds `AffineSubmoduleData.FinrankFiberInfEq`: at every closed point `x` in `U`, the
extensions of scalars of `D₁.submodule U` and `D₂.submodule U` to the residue field at `x` meet in
a subspace of dimension `a x`. -/
theorem finrankFiberInfEq_iff {D₁ D₂ : M.AffineSubmoduleData} {a : X → ℕ} {U : X.affineOpens} :
    D₁.FinrankFiberInfEq D₂ a U ↔ ∀ x : U.val, IsClosed {(x : X)} →
      finrank (U.property.primeIdealOf x).asIdeal.ResidueField
        ↥((D₁.submodule U).baseChange (U.property.primeIdealOf x).asIdeal.ResidueField ⊓
          (D₂.submodule U).baseChange (U.property.primeIdealOf x).asIdeal.ResidueField) = a x :=
  Iff.rfl

section Quasicoherent

variable [M.IsQuasicoherent]

/-- The sections of a finite locally free sheaf over an affine open are finite and projective. -/
private theorem finite_projective_sections (hM : isFiniteLocallyFree X M) (U : X.affineOpens) :
    Module.Finite Γ(X, U) Γ(M, U) ∧ Module.Projective Γ(X, U) Γ(M, U) :=
  (M.isFiniteLocallyFree_iff_forall_isAffineOpen).mp hM U U.property

/-- **A locally split submodule of a finite locally free sheaf is finite locally free.** -/
theorem isFiniteLocallyFree_sheaf (hM : isFiniteLocallyFree X M) {D : M.AffineSubmoduleData}
    (hD : D.IsLocallySplit) : isFiniteLocallyFree X D.sheaf := by
  refine (D.sheaf.isFiniteLocallyFree_iff_forall_isAffineOpen).mpr fun U hU ↦ ?_
  obtain ⟨_, _⟩ := finite_projective_sections hM ⟨U, hU⟩
  obtain ⟨q, hq⟩ := hD ⟨U, hU⟩
  have := Module.Finite.of_isCompl hq
  have := Module.Projective.of_isCompl hq
  exact ⟨Module.Finite.equiv (D.sectionsEquiv ⟨U, hU⟩).symm,
    Module.Projective.of_equiv (D.sectionsEquiv ⟨U, hU⟩).symm⟩

/-- **Locally split submodules are those with finite locally free quotient.** A submodule of a
finite locally free sheaf is locally split exactly when the quotient by it is finite locally
free. -/
theorem isLocallySplit_iff_isFiniteLocallyFree_quotient (hM : isFiniteLocallyFree X M)
    {D : M.AffineSubmoduleData} : D.IsLocallySplit ↔ isFiniteLocallyFree X D.quotient := by
  rw [D.quotient.isFiniteLocallyFree_iff_forall_isAffineOpen]
  refine ⟨fun hD U hU ↦ ?_, fun hQ U ↦ ?_⟩
  · obtain ⟨_, _⟩ := finite_projective_sections hM ⟨U, hU⟩
    have := Module.Projective.quotient_of_isCompl (hD ⟨U, hU⟩).choose_spec
    exact ⟨Module.Finite.equiv (D.sectionsQuotientEquiv ⟨U, hU⟩).symm,
      Module.Projective.of_equiv (D.sectionsQuotientEquiv ⟨U, hU⟩).symm⟩
  · have := (hQ U U.property).right
    have := Module.Projective.of_equiv (D.sectionsQuotientEquiv U)
    exact (D.submodule U).isComplemented_of_projective_quotient

end Quasicoherent

section Intersection

open TauCeti.AlgebraicGeometry

variable [IsReduced X] [JacobsonSpace X] {E : FiniteLocallyFreeSheaf X}
  {D₁ D₂ : E.obj.AffineSubmoduleData} {a : X → ℕ} (ha : IsLocallyConstant a)

section Affine

variable {U : X.affineOpens} (h₁ : IsComplemented (D₁.submodule U))
  (h₂ : IsComplemented (D₂.submodule U))
include ha h₁ h₂

omit [IsReduced X] in
/-- On an affine open `U` of a Jacobson scheme, if the fibres of two direct summands meet at the
closed points of `X` in `U` in subspaces of dimension given by a locally constant function `a`,
then they do so at every point of `U`. -/
private theorem finrank_baseChange_inf_eq
    (h : D₁.FinrankFiberInfEq D₂ a U)
    (p : PrimeSpectrum Γ(X, U)) :
    finrank p.asIdeal.ResidueField ↥((D₁.submodule U).baseChange p.asIdeal.ResidueField ⊓
      (D₂.submodule U).baseChange p.asIdeal.ResidueField) = a (U.property.fromSpec p) := by
  obtain ⟨_, _⟩ := finite_projective_sections E.property U
  have hU : IsAffineOpen (U : X.Opens) := U.property
  have hopen := hU.fromSpec.isOpenEmbedding
  have : JacobsonSpace (PrimeSpectrum Γ(X, U)) := JacobsonSpace.of_isOpenEmbedding hopen
  have := PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mpr this
  refine Submodule.finrank_baseChange_inf_eq_of_isJacobsonRing h₁ h₂
    (ha.comp_continuous hU.fromSpec.continuous) (fun m hm ↦ ?_) p
  -- The point of `U` corresponding to the maximal ideal `m` is closed in `X`.
  let x : U.val := ⟨hU.fromSpec m, hU.range_fromSpec.le ⟨m, rfl⟩⟩
  have hxX : (x : X) = hU.fromSpec m := rfl
  have hx : IsClosed {(x : X)} := by
    have hm : m ∈ closedPoints (PrimeSpectrum Γ(X, U)) :=
      mem_closedPoints_iff.mpr ((PrimeSpectrum.isClosed_singleton_iff_isMaximal m).mpr hm)
    -- `fromSpec` is an open embedding of a Jacobson space, so it preserves closed points.
    have hm' : m ∈ hU.fromSpec ⁻¹' closedPoints X :=
      (Set.ext_iff.mp hopen.preimage_closedPoints m).mpr hm
    rw [hxX]
    exact mem_closedPoints_iff.mp (Set.mem_preimage.mp hm')
  have hxm : U.property.primeIdealOf x = m := hopen.injective (hU.fromSpec_primeIdealOf x)
  rw [← hxm]
  -- `fromSpec` sends the prime of `Γ(X, U)` corresponding to `x` back to `x`.
  exact (h x hx).trans (congrArg a (hU.fromSpec_primeIdealOf x).symm)

omit [IsReduced X] in
/-- Under the hypothesis of `finrank_baseChange_inf_eq`, the dimension of the intersection of the
fibres is a locally constant function on `Spec Γ(X, U)`. -/
private theorem isLocallyConstant_finrank_baseChange_inf
    (h : D₁.FinrankFiberInfEq D₂ a U) :
    IsLocallyConstant fun p : PrimeSpectrum Γ(X, U) ↦ finrank p.asIdeal.ResidueField
      ↥((D₁.submodule U).baseChange p.asIdeal.ResidueField ⊓
        (D₂.submodule U).baseChange p.asIdeal.ResidueField) := by
  simp_rw [finrank_baseChange_inf_eq ha h₁ h₂ h]
  exact ha.comp_continuous U.property.fromSpec.continuous

/-- On an affine open `U` of a reduced Jacobson scheme, the intersection of two subbundles of a
finite locally free sheaf whose fibres meet at the closed points of `X` in `U` in subspaces of
locally constant dimension is a direct summand over `U`. -/
theorem isComplemented_submodule_inf
    (h : D₁.FinrankFiberInfEq D₂ a U) :
    IsComplemented ((D₁ ⊓ D₂).submodule U) := by
  obtain ⟨_, _⟩ := finite_projective_sections E.property U
  exact Submodule.isComplemented_inf_of_isLocallyConstant h₁ h₂
    (isLocallyConstant_finrank_baseChange_inf ha h₁ h₂ h)

/-- **Fibres of an intersection of subbundles.** On an affine open `U` of a reduced Jacobson scheme,
if the fibres of two subbundles of a finite locally free sheaf meet at the closed points of `X` in
`U` in subspaces of locally constant dimension, then the formation of their intersection commutes
with every extension of scalars `Γ(X, U) → A`. For `A` a residue field, the fibre of the
intersection is the intersection of the fibres. -/
theorem baseChange_submodule_inf
    (h : D₁.FinrankFiberInfEq D₂ a U)
    (A : Type*) [Ring A] [Algebra Γ(X, U) A] :
    ((D₁ ⊓ D₂).submodule U).baseChange A =
      (D₁.submodule U).baseChange A ⊓ (D₂.submodule U).baseChange A := by
  obtain ⟨_, _⟩ := finite_projective_sections E.property U
  exact Submodule.baseChange_inf_of_isLocallyConstant h₁ h₂
    (isLocallyConstant_finrank_baseChange_inf ha h₁ h₂ h) A

/-- **Rank of an intersection of subbundles.** On an affine open `U` of a reduced Jacobson scheme,
if the fibres of two subbundles of a finite locally free sheaf meet at the closed points of `X` in
`U` in subspaces of dimension given by a locally constant function `a`, then their intersection
has rank `a(x)` at the prime of `Γ(X, U)` corresponding to each point `x` of `U`. -/
theorem rankAtStalk_submodule_inf
    (h : D₁.FinrankFiberInfEq D₂ a U)
    (p : PrimeSpectrum Γ(X, U)) :
    rankAtStalk ↥((D₁ ⊓ D₂).submodule U) p = a (U.property.fromSpec p) := by
  obtain ⟨_, _⟩ := finite_projective_sections E.property U
  rw [submodule_inf, Submodule.rankAtStalk_inf_of_isLocallyConstant h₁ h₂
    (isLocallyConstant_finrank_baseChange_inf ha h₁ h₂ h) p]
  exact finrank_baseChange_inf_eq ha h₁ h₂ h p

end Affine

variable (h₁ : D₁.IsLocallySplit) (h₂ : D₂.IsLocallySplit)
include ha h₁ h₂

/-- **Intersection of subbundles** (Breuil–Hellmann–Schraen, Lemma 2.2.2). On a reduced scheme which
is a Jacobson space, for instance a reduced scheme locally of finite type over a field, let `D₁`
and `D₂` be subbundles of a finite locally free sheaf whose fibres at every closed point `x` meet
in a subspace of dimension `a(x)`, for a locally constant function `a`. Then their intersection is
again a subbundle. -/
theorem isLocallySplit_inf_of_finrank_eq
    (h : ∀ U, D₁.FinrankFiberInfEq D₂ a U) :
    (D₁ ⊓ D₂).IsLocallySplit :=
  fun U ↦ isComplemented_submodule_inf ha (h₁ U) (h₂ U) (h U)

/-- On a reduced Jacobson scheme, the intersection of two subbundles of a finite locally free
sheaf whose fibres at closed points meet in subspaces of locally constant dimension is finite
locally free. -/
theorem isFiniteLocallyFree_sheaf_inf
    (h : ∀ U, D₁.FinrankFiberInfEq D₂ a U) :
    isFiniteLocallyFree X (D₁ ⊓ D₂).sheaf :=
  isFiniteLocallyFree_sheaf E.property (isLocallySplit_inf_of_finrank_eq ha h₁ h₂ h)

/-- **Rank of an intersection of subbundles.** On a reduced Jacobson scheme, the intersection of
two subbundles of a finite locally free sheaf whose fibres at every closed point `x` meet in a
subspace of dimension `a(x)`, for a locally constant function `a`, is a finite locally free sheaf
of rank `a`. -/
theorem rank_sheaf_inf_apply (h : ∀ U, D₁.FinrankFiberInfEq D₂ a U) (x : X) :
    FiniteLocallyFreeSheaf.rank
      ⟨(D₁ ⊓ D₂).sheaf, isFiniteLocallyFree_sheaf_inf ha h₁ h₂ h⟩ x = a x := by
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let U : X.affineOpens := ⟨V, hV⟩
  -- `x` is the image in `X` of the prime of `Γ(X, V)` corresponding to it.
  have hx : hV.fromSpec (hV.primeIdealOf ⟨x, hxV⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  rw [← hx, ← FiniteLocallyFreeSheaf.rankAtStalk_sections _ hV]
  exact (congrFun (rankAtStalk_eq_of_equiv ((D₁ ⊓ D₂).sectionsEquiv U)) _).trans
    (rankAtStalk_submodule_inf ha (h₁ U) (h₂ U) (h U) _)

end Intersection

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
