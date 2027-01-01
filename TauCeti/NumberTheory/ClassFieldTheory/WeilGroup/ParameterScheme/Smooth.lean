/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.CrossedCocycle
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ParameterScheme.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.Algebra.AlgebraicGroup.Smooth.CrossedCocycle.Tame

/-!
# Smooth points of the parameter scheme

Let `K` be a nonarchimedean local field, and let `W_K⁰ = WeilDiscretization Δ` be its discretized
Weil group, where `Δ` consists of classes of elements of the Weil group and is isomorphic to the
tame group `⟨F, τ | F * τ * F⁻¹ = τ ^ q⟩`. Let `W_K⁰` act on a smooth affine group `G` over a ring
`k` in which the residue characteristic is invertible, by an action with open kernel. Let `χ` be the
character of `Δ` with `χ F = q` and `χ τ = 1`. If `q` is the order of the residue field and `F` is
the class of an arithmetic Frobenius lift, then `χ` gives the Tate twist.

This file gives a criterion for a point of the parameter scheme to be smooth over `k`. Let `L` be a
field over `k`, and let `c` be a locally constant crossed cocycle with values in `G(L)`. If the only
linear form `ψ` on `L ⊗ 𝔤` with `ψ (Ad(c w) (w • z)) = χ w * ψ z` is zero, then the parameter scheme
is smooth at the point given by `c`. The condition is the vanishing of the Tate-twisted coadjoint
invariants of `c`, which are written `H⁰(W_K⁰, 𝔤*(1))`. In the statements it is the vanishing of the
`χ⁻¹`-eigenspace of the dual of the adjoint representation of `c`. For crossed cocycles of `W_K`
instead of `W_K⁰`, the module of these invariants is
`TauCeti.CrossedCocycle.twistedCoadjointInvariants`.

The obstruction groups in the proof are those of the discrete groups `W_K⁰ / N`. Here `N` is an open
subgroup of wild inertia that is normal in `W_K⁰` and acts trivially on `G`. If `c` is trivial on
such an `N`, then `L ⊗ 𝔤` is a representation of `W_K⁰ / N`, and by duality the condition is
equivalent to the vanishing of the group cohomology `H²(W_K⁰ / N, L ⊗ 𝔤)`.

This file does not compare these groups with the continuous cohomology of the Weil group `W_K`, and
it does not prove the converse of the criterion.

## Main results

* `TauCeti.ClassFieldTheory.WeilDiscretization.exists_formallySmooth_away_parameterFiltration`: the
  criterion for formal smoothness of the coordinate rings of the finite-wild pieces.
* `TauCeti.ClassFieldTheory.WeilDiscretization.parameterSchemePointsIso_hom_app_mem_smoothLocus`:
  the criterion for smoothness of the parameter scheme.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Corollary VIII.2.3.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory ValuativeRel
open TauCeti.CommHopfAlgCat

namespace TauCeti.ClassFieldTheory.WeilDiscretization

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Subgroup (tameQuotient K)} {k : Type u} [CommRing k]
  {H : _root_.CommHopfAlgCat.{u} k} {ρ : WeilDiscretization Δ →* Aut H}
  [Algebra.FormallySmooth k H]

/-- Let `P` be an open subgroup of wild inertia that is normal in `W_K⁰` and acts trivially on `G`,
and let `A` corepresent the crossed cocycles that are trivial on `P`. Let `x : A → L` be the point
with values in a field that corresponds to the crossed cocycle `c`. If the Tate-twisted coadjoint
invariants of `c` are zero, then `A[1/f]` is formally smooth for some `f` with `x f ≠ 0`. -/
theorem exists_formallySmooth_away_of_cocyclesTrivialOn
    [Module.Finite k (Bialgebra.CotangentSpace k H)] {P : Subgroup (wildInertiaSubgroup K)}
    [(P.map (ofWild Δ)).Normal] (hPρ : P.map (ofWild Δ) ≤ ρ.ker)
    (hP : IsOpen (P : Set (wildInertiaSubgroup K))) (hp : IsUnit (ringChar 𝓀[K] : k))
    (hΔ : Δ ≤ (weilToTameQuotient K).range) {q : ℕ} (e : TameGroup q ≃* Δ) {χ : Δ →* kˣ}
    (hF : (χ (e (TameGroup.arithFrob q)) : k) = q) (hτ : χ (e (TameGroup.τ q)) = 1)
    {A : CommAlgCat.{u} k}
    (E : (cocyclesTrivialOn ρ (P.map (ofWild Δ))).toFunctor.CorepresentableBy A)
    {L : Type u} [Field L] [Algebra k L] (x : A →ₐ[k] L)
    {c : CrossedCocycle (pointsAction ρ L)} (hc : (E.homEquiv (CommAlgCat.ofHom x)).val = c)
    (hx : c.adjointRepresentation.dual.charEigenspace
      ((Units.map (algebraMap k L : k →* L)).comp (χ.comp (toTame Δ)))⁻¹ = ⊥) :
    ∃ f : A, x f ≠ 0 ∧ Algebra.FormallySmooth k (Localization.Away f) := by
  refine E.exists_formallySmooth_away_of_cocyclesTrivialOn hPρ
    (presentedGroupEquivQuotientKer P hΔ e)
    (isUnit_natCard_ker_quotientToTame hP (ringChar 𝓀[K]) hp)
    (χ := χ.comp (QuotientGroup.quotientKerEquivOfSurjective _
      (quotientToTame_surjective P hΔ)).toMonoidHom) (by simpa using hF) (by simpa using hτ) x hc ?_
  rw [← hx]
  congr 2
  ext w
  simp

/-- **Formal smoothness of the finite-wild pieces near a point.** Let `x` be a point with values in
a field `L` of the coordinate ring of the piece `N`, and let `c` be the corresponding crossed
cocycle of `W_K⁰`. If the Tate-twisted coadjoint invariants of `c` are zero, then the localization
of the coordinate ring at some `f` with `x f ≠ 0` is formally smooth. -/
theorem exists_formallySmooth_away_parameterFiltration [Algebra.FiniteType k H]
    (hp : IsUnit (ringChar 𝓀[K] : k)) (hρ : IsOpen (ρ.ker : Set (WeilDiscretization Δ)))
    (hΔ : Δ ≤ (weilToTameQuotient K).range) {q : ℕ} (e : TameGroup q ≃* Δ) {χ : Δ →* kˣ}
    (hF : (χ (e (TameGroup.arithFrob q)) : k) = q) (hτ : χ (e (TameGroup.τ q)) = 1)
    (N : ((wildKer ρ).relOpenNormal)ᵒᵈ) {L : Type u} [Field L]
    [Algebra k L] (x : (parameterFiltration ρ hp).coordinateRing N →ₐ[k] L)
    {c : CrossedCocycle (pointsAction ρ L)}
    (hc : (((parameterFiltration ρ hp).corepresentableBy N).homEquiv (CommAlgCat.ofHom x)).val = c)
    (hx : c.adjointRepresentation.dual.charEigenspace
      ((Units.map (algebraMap k L : k →* L)).comp (χ.comp (toTame Δ)))⁻¹ = ⊥) :
    ∃ f, x f ≠ 0 ∧ Algebra.FormallySmooth k (Localization.Away f) := by
  -- The subgroup `N` is the image of an open subgroup `P` of wild inertia.
  obtain ⟨P, hP, hPN⟩ : ∃ P : Subgroup (wildInertiaSubgroup K),
      IsOpen (P : Set (wildInertiaSubgroup K)) ∧ P.map (ofWild Δ) = N.ofDual :=
    ⟨(N.ofDual : Subgroup _).comap (ofWild Δ),
      (Subgroup.isOpen_of_relOpenNormal (isOpen_wildKer hρ) N.ofDual).preimage
        (isOpenEmbedding_ofWild Δ).continuous,
      Subgroup.map_comap_eq_self
        ((Subgroup.relOpenNormal_le N.ofDual).trans (wildKer_le_range ρ))⟩
  have : (P.map (ofWild Δ)).Normal := hPN ▸ inferInstance
  have hT : (parameterFiltration ρ hp).piece N = cocyclesTrivialOn ρ (P.map (ofWild Δ)) := by
    rw [hPN, wildFiltration_piece, top_inf_eq]
  exact exists_formallySmooth_away_of_cocyclesTrivialOn
    (hPN.trans_le ((Subgroup.relOpenNormal_le N.ofDual).trans (wildKer_le_ker ρ))) hP hp hΔ e hF hτ
    (((parameterFiltration ρ hp).corepresentableBy N).ofIso
      { hom := Subfunctor.homOfLe hT.le, inv := Subfunctor.homOfLe hT.ge }) x
    -- The inclusion of a subfunctor does not change the underlying crossed cocycle.
    (by rw [Functor.CorepresentableBy.ofIso_homEquiv_apply, Subfunctor.homOfLe_app]; exact hc) hx

/-- **A criterion for smoothness of the parameter scheme at a point.** Let `c` be a locally constant
crossed cocycle of `W_K⁰` with values in the `L`-points of a smooth affine group, for a field `L`
over `k`. If the Tate-twisted coadjoint invariants of `c` are zero, then the structure morphism of
the parameter scheme is smooth at the image of the point `Spec L → parameterScheme ρ hp` given by
`c`. -/
theorem parameterSchemePointsIso_hom_app_mem_smoothLocus [Algebra.FinitePresentation k H]
    (hp : IsUnit (ringChar 𝓀[K] : k)) (hρ : IsOpen (ρ.ker : Set (WeilDiscretization Δ)))
    (hΔ : Δ ≤ (weilToTameQuotient K).range)
    {q : ℕ} (e : TameGroup q ≃* Δ) {χ : Δ →* kˣ} (hF : (χ (e (TameGroup.arithFrob q)) : k) = q)
    (hτ : χ (e (TameGroup.τ q)) = 1) {L : Type u} [Field L] [Algebra k L]
    (c : (locallyConstantCocycles ρ).toFunctor.obj (.of k L))
    (hx : (CrossedCocycle.adjointRepresentation (ρ := ρ) (A := L) c.val).dual.charEigenspace
      ((Units.map (algebraMap k L : k →* L)).comp (χ.comp (toTame Δ)))⁻¹ = ⊥)
    (y : ((algSpec (.of k)).obj (.op (.of k L))).left) :
    haveI := Group.IsFinitelyPresented.equiv e
    haveI := locallyOfFinitePresentation_parameterScheme_hom hp hρ hΔ
    ((parameterSchemePointsIso hp hρ).hom.app (.of k L) c).left y ∈
      (parameterScheme ρ hp).hom.smoothLocus := by
  have := Group.IsFinitelyPresented.equiv e
  have := locallyOfFinitePresentation_parameterScheme_hom hp hρ hΔ
  obtain ⟨N, hN⟩ : ∃ N, c.val ∈ ((parameterFiltration ρ hp).piece N).obj (.of k L) := by
    have := (iSup_parameterFiltration_piece hp hρ).ge (.of k L) c.property
    rw [Subfunctor.iSup_obj] at this
    exact Set.mem_iUnion.1 this
  obtain ⟨x, hxc⟩ :=
    ((parameterFiltration ρ hp).corepresentableBy N).homEquiv.surjective ⟨c.val, hN⟩
  obtain ⟨f, hf, h⟩ := exists_formallySmooth_away_parameterFiltration hp hρ hΔ e hF hτ N x.hom
    (congrArg Subtype.val hxc) hx
  have := finitePresentation_parameterFiltration hp hρ hΔ N
  -- The point is the image of `z`, the kernel of `x` in the spectrum of the coordinate ring of `N`.
  let y' : PrimeSpectrum L := y
  let z := PrimeSpectrum.comap x.hom.toRingHom y'
  -- The scheme `algSpec L` is `Spec L` by definition, and `algSpec x` is `Spec x`.
  have hy : ((algSpec (.of k)).map x.op).left y = z :=
    (congrArg (fun g : Spec (.of L) ⟶ Spec (.of ((parameterFiltration ρ hp).coordinateRing N)) ↦
      g y') (algSpec_map_left_ofAlgHom k x.hom)).trans (Spec.map_apply _ _)
  have hz : ((algSpec (.of k)).map x.op ≫ (parameterFiltration ρ hp).ι N).left y =
      ((parameterFiltration ρ hp).ι N).left z := by
    rw [Over.comp_left, Scheme.Hom.comp_apply, hy]
  have hfz : f ∉ z.asIdeal := fun hfz ↦
    y'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 hfz) hf.isUnit)
  have hzs : ((parameterFiltration ρ hp).ι N).left z ∈ (parameterScheme ρ hp).hom.smoothLocus :=
    ((parameterFiltration ρ hp).ι_mem_smoothLocus_iff z).2
      (Algebra.basicOpen_subset_smoothLocus_iff.2 h hfz)
  rw [parameterSchemePointsIso_hom_app_apply hp hρ c hN, ← hxc, Equiv.symm_apply_apply, hz]
  exact hzs

end TauCeti.ClassFieldTheory.WeilDiscretization
