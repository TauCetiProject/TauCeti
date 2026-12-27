/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import TauCeti.AlgebraicGeometry.FiniteEtale.GroupScheme
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
public import TauCeti.Topology.Algebra.Ring.ConvergentFunction
import TauCeti.AlgebraicGeometry.FiniteEtale.Henselian
import TauCeti.AlgebraicGeometry.Limits.GrpObj
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.RingTheory.Henselian.ConvergentFunction

/-!
# Finite étale group schemes are locally constant in the analytic topology

Let `L` be a complete normed field and `G` a finite étale group scheme over a scheme
`X`. The fibre of `G` at an `L`-point `x` of `X` is, up to isomorphism of group schemes over `L`, a
locally constant function of `x` for the analytic topology on `X(L)`.

The proof treats all points near `x₀` at once. Locally `X` is the spectrum of a ring `R`, and a
family of homomorphisms `R → L` converging pointwise along a filter `l` is one homomorphism from `R`
to the ring `F` of functions converging along `l` (`Filter.convergentSubring.lift`). Pull `G` back
to `F` along the family, and along the constant family at its limit `x₀`. Both pullbacks have
fibre `G_{x₀}` at the limit. The germs of convergent functions form a henselian local ring with
residue field `L`
(`Filter.convergentSubring.henselianLocalRing_of_isLocalization_atPrime`), over which finite étale
group schemes with isomorphic special fibres are isomorphic. This isomorphism is defined over
`F[1/f]` for some function `f` with nonzero limit, and evaluation at `t` factors through `F[1/f]`
once `f t ≠ 0`, which holds for `t` far along `l`.

The filter `l` is arbitrary, so no countability or metrizability of the space of points is needed,
and `L` may be archimedean.

## Main results

* `TauCeti.FiniteEtaleScheme.eventually_nonempty_mapGrp_overPullback_iso_of_tendsto`: the fibres of
  a finite étale group scheme over `Spec R` along a convergent family of homomorphisms `R → L` are
  eventually isomorphic to the fibre at the limit.
* `TauCeti.FiniteEtaleScheme.eventually_nonempty_mapGrp_overPullback_iso`: the fibres of a finite
  étale group scheme over `X` at the points of `X(L)` near `x₀` are isomorphic to the fibre at `x₀`.
* `TauCeti.FiniteEtaleScheme.eventually_nonempty_mapGrp_overPullback_iso_chartPoint`: the same for a
  group scheme over `X` which is finite étale over an affine open chart containing `x₀`.

## References

* [Stacks Project, Lemma 15.13.2](https://stacks.math.columbia.edu/tag/09ZL), for finite étale
  algebras over a henselian pair.
* B. Conrad, *Weil and Grothendieck approaches to adelic points*, for the topology on `X(L)`.
-/

public section

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.FiniteEtaleScheme

/-- The base change of a finite étale group scheme is finite étale. -/
private theorem isFinite_and_etale_mapGrp_overPullback {S T : Scheme.{u}} (f : T ⟶ S)
    (G : Grp (Over S)) [IsFinite G.X.hom] [Etale G.X.hom] :
    IsFinite ((Over.pullback f).mapGrp.obj G).X.hom ∧
      Etale ((Over.pullback f).mapGrp.obj G).X.hom :=
  ⟨inferInstanceAs (IsFinite (Limits.pullback.snd G.X.hom f)),
    inferInstanceAs (Etale (Limits.pullback.snd G.X.hom f))⟩

/-- The spectrum turns a composite of ring homomorphisms into the composite of the spectra. -/
private theorem specMap_ofHom_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} {h : A →+* C} (hgf : g.comp f = h) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom h) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hgf]

variable {L : Type u} [NormedField L] [CompleteSpace L]

/-- Two finite étale group schemes over the ring of functions converging along `l` whose base
changes along the limit homomorphism are isomorphic are already isomorphic over the ring `O` of
germs of convergent functions, which is a henselian local ring with residue field `L`. -/
private theorem nonempty_iso_germs {T : Type u} {l : Filter T} [l.NeBot]
    {G H : Grp (Over (Spec (.of (l.convergentSubring L))))} [IsFinite G.X.hom] [Etale G.X.hom]
    [IsFinite H.X.hom] [Etale H.X.hom] (O : Type u) [CommRing O] [Algebra (l.convergentSubring L) O]
    [IsLocalization.AtPrime O (RingHom.ker (convergentSubring.limRingHom l L))]
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom
        (convergentSubring.limRingHom l L)))).mapGrp.obj G ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom
        (convergentSubring.limRingHom l L)))).mapGrp.obj H) :
    Nonempty ((Over.pullback (Spec.algebraMap (l.convergentSubring L) O)).mapGrp.obj G ≅
      (Over.pullback (Spec.algebraMap (l.convergentSubring L) O)).mapGrp.obj H) := by
  let ρ := convergentSubring.limRingHom l L
  have : HenselianLocalRing O :=
    convergentSubring.henselianLocalRing_of_isLocalization_atPrime (l := l) (L := L) O
  -- The limit factors through a surjection `O → L`, whose kernel is the maximal ideal.
  let ψ : O →+* L := IsLocalization.lift (M := (RingHom.ker ρ).primeCompl) (g := ρ)
    fun f ↦ isUnit_iff_ne_zero.mpr f.property
  have hψ : ψ.comp (algebraMap _ O) = ρ := IsLocalization.lift_comp _
  let : Algebra O L := ψ.toAlgebra
  have hsurj : Function.Surjective (algebraMap O L) := .of_comp (g := algebraMap _ O) (by
    rw [RingHom.algebraMap_toAlgebra, ← RingHom.coe_comp, hψ]
    exact convergentSubring.limRingHom_surjective)
  have : HenselianRing O (RingHom.ker (algebraMap O L)) := by
    rw [IsLocalRing.ker_eq_maximalIdeal (algebraMap O L) hsurj]
    infer_instance
  have := isEquivalence_pullback_of_surjective hsurj
  obtain ⟨_, _⟩ := isFinite_and_etale_mapGrp_overPullback (Spec.algebraMap _ O) G
  obtain ⟨_, _⟩ := isFinite_and_etale_mapGrp_overPullback (Spec.algebraMap _ O) H
  let K := Over.mapGrpPullbackCompOfEq _ (specMap_ofHom_comp hψ)
  exact nonempty_iso_of_mapGrp_overPullback_iso (.ofFullyFaithful _)
    (K.app G ≪≫ e ≪≫ (K.app H).symm)

/-- Two finite étale group schemes over the ring of functions converging along `l` whose base
changes along the limit homomorphism are isomorphic have isomorphic base changes along evaluation at
`t`, for `t` far along `l`. -/
theorem eventually_nonempty_mapGrp_overPullback_evalRingHom_iso {T : Type u} {l : Filter T}
    [l.NeBot] {G H : Grp (Over (Spec (.of (l.convergentSubring L))))} [IsFinite G.X.hom]
    [Etale G.X.hom] [IsFinite H.X.hom] [Etale H.X.hom]
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom
        (convergentSubring.limRingHom l L)))).mapGrp.obj G ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom
        (convergentSubring.limRingHom l L)))).mapGrp.obj H) :
    ∀ᶠ t in l, Nonempty
      ((Over.pullback (Spec.map (CommRingCat.ofHom
          (convergentSubring.evalRingHom l L t)))).mapGrp.obj G ≅
        (Over.pullback (Spec.map (CommRingCat.ofHom
          (convergentSubring.evalRingHom l L t)))).mapGrp.obj H) := by
  let M := (RingHom.ker (convergentSubring.limRingHom l L)).primeCompl
  -- An isomorphism over the germs spreads out to the locus where some function `f` with nonzero
  -- limit does not vanish, which contains `t` far along `l`.
  obtain ⟨eO⟩ := nonempty_iso_germs (Localization M) e
  obtain ⟨f, ⟨ef⟩⟩ := M.exists_mapGrp_overPullback_localizationAway_iso (Localization M) eO
  filter_upwards [convergentSubring.eventually_ne_zero f.property] with t ht
  have ht' : IsUnit (convergentSubring.evalRingHom l L t f) := by
    simpa only [convergentSubring.evalRingHom_apply, isUnit_iff_ne_zero] using ht
  let K := Over.mapGrpPullbackCompOfEq _ (specMap_ofHom_comp
    (IsLocalization.Away.lift_comp (S := Localization.Away (f : l.convergentSubring L)) _ ht'))
  exact ⟨(K.app G).symm ≪≫ (Over.pullback _).mapGrp.mapIso ef ≪≫ K.app H⟩

/-- **Finite étale group schemes along a convergent family of points.** Let `x t : R →+* L` be ring
homomorphisms to a complete normed field converging pointwise to `x₀` along a filter
`l`, and let `G` be a finite étale group scheme over `Spec R`. For `t` far along `l`, the base
change of `G` along `x t` is isomorphic, as a group scheme over `L`, to that along `x₀`. -/
theorem eventually_nonempty_mapGrp_overPullback_iso_of_tendsto {T : Type u} {l : Filter T}
    {R : Type u} [CommRing R] {x : T → R →+* L} {x₀ : R →+* L}
    (hx : ∀ r, Tendsto (x · r) l (𝓝 (x₀ r))) (G : Grp (Over (Spec (.of R)))) [IsFinite G.X.hom]
    [Etale G.X.hom] :
    ∀ᶠ t in l, Nonempty
      ((Over.pullback (Spec.map (CommRingCat.ofHom (x t)))).mapGrp.obj G ≅
        (Over.pullback (Spec.map (CommRingCat.ofHom x₀))).mapGrp.obj G) := by
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  -- Compare the pullback of `G` along the family with that along the constant family `x₀`.
  let φ := convergentSubring.lift x x₀ hx
  let κ := (convergentSubring.constRingHom l L).comp x₀
  obtain ⟨_, _⟩ := isFinite_and_etale_mapGrp_overPullback (Spec.map (CommRingCat.ofHom φ)) G
  obtain ⟨_, _⟩ := isFinite_and_etale_mapGrp_overPullback (Spec.map (CommRingCat.ofHom κ)) G
  have hφ := convergentSubring.limRingHom_comp_lift hx
  have hκ : (convergentSubring.limRingHom l L).comp κ = x₀ := by
    rw [← RingHom.comp_assoc, convergentSubring.limRingHom_comp_constRingHom, RingHom.id_comp]
  have hκt (t : T) : (convergentSubring.evalRingHom l L t).comp κ = x₀ := by
    rw [← RingHom.comp_assoc, convergentSubring.evalRingHom_comp_constRingHom, RingHom.id_comp]
  -- Both have the fibre of `G` at `x₀` as base change along the limit homomorphism.
  have h := eventually_nonempty_mapGrp_overPullback_evalRingHom_iso
    ((Over.mapGrpPullbackCompOfEq _ (specMap_ofHom_comp hφ)).app G ≪≫
      ((Over.mapGrpPullbackCompOfEq _ (specMap_ofHom_comp hκ)).app G).symm)
  filter_upwards [h] with t ⟨e⟩
  have hφt := convergentSubring.evalRingHom_comp_lift hx t
  exact ⟨((Over.mapGrpPullbackCompOfEq _ (specMap_ofHom_comp hφt)).app G).symm ≪≫ e ≪≫
    (Over.mapGrpPullbackCompOfEq _ (specMap_ofHom_comp (hκt t))).app G⟩

section Points

open SchemePointTopology

variable {k : Type u} [CommRing k] [Algebra k L] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  (G : Grp (Over X))

/-- Let `i : Spec A ⟶ X` be an affine open chart over which the group scheme `G` over `X` is finite
étale. For `x` near `x₀` in `X(L)`, where `x₀` lies in the chart, the fibre of `G` at `x` is
isomorphic, as a group scheme over `L`, to the fibre at `x₀`. -/
theorem eventually_nonempty_mapGrp_overPullback_iso_chartPoint (A : CommAlgCat.{u} k)
    (i : Spec (.of A) ⟶ X) (hi : i ≫ f = Spec.algebraMap k A) [IsOpenImmersion i]
    [IsFinite ((Over.pullback i).mapGrp.obj G).X.hom]
    [Etale ((Over.pullback i).mapGrp.obj G).X.hom] (a₀ : A →ₐ[k] L) :
    ∀ᶠ x in 𝓝 (chartPoint f A i hi a₀), Nonempty ((Over.pullback x.val).mapGrp.obj G ≅
      (Over.pullback (chartPoint f A i hi a₀).val).mapGrp.obj G) := by
  -- The points near `a₀` in the chart are the homomorphisms `A →ₐ[k] L` near `a₀`.
  rw [← (isOpenEmbedding_chartPoint f A i hi).map_nhds_eq, eventually_map]
  have h := eventually_nonempty_mapGrp_overPullback_iso_of_tendsto (l := 𝓝 a₀)
    (x := fun a : A →ₐ[k] L ↦ a.toRingHom) (x₀ := a₀.toRingHom)
    (fun r ↦ (PointTopology.continuous_eval r).tendsto a₀) ((Over.pullback i).mapGrp.obj G)
  filter_upwards [h] with a ⟨e⟩
  let K (b : A →ₐ[k] L) := Over.mapGrpPullbackCompOfEq _ (chartPoint_val f A i hi b).symm
  exact ⟨((K a).app G).symm ≪≫ e ≪≫ (K a₀).app G⟩

/-- **Finite étale group schemes are locally constant in the analytic topology.** Let `X` be a
scheme over `k`, let `G` be a finite étale group scheme over `X`, and let `L` be a complete normed
field which is a `k`-algebra. For `x` near `x₀` in `X(L)`, the fibre of `G` at `x` is isomorphic, as
a group scheme over `L`, to the fibre at `x₀`. -/
theorem eventually_nonempty_mapGrp_overPullback_iso [IsFinite G.X.hom] [Etale G.X.hom]
    (x₀ : Points (R := L) f) :
    ∀ᶠ x in 𝓝 x₀, Nonempty
      ((Over.pullback x.val).mapGrp.obj G ≅ (Over.pullback x₀.val).mapGrp.obj G) := by
  obtain ⟨A, i, hi, _, a₀, rfl⟩ := exists_mem_range_chartPoint f x₀
  obtain ⟨_, _⟩ := isFinite_and_etale_mapGrp_overPullback i G
  exact eventually_nonempty_mapGrp_overPullback_iso_chartPoint G A i hi a₀

end Points

end TauCeti.FiniteEtaleScheme
