/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Henselian
import TauCeti.AlgebraicGeometry.Cohomology.Cech.InfinitesimalLift
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.Idempotent
import TauCeti.AlgebraicGeometry.Scheme.JacobsonRadical
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Radical
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Open and closed subsets of a proper flat scheme over a henselian local ring

Let `R` be a Noetherian henselian local ring and `X` a proper flat scheme over `Spec R`. Then
intersection with the closed fibre `X₀` is a bijection from the open and closed subsets of `X` to
those of `X₀`.

Injectivity holds because `X ⟶ Spec R` is a closed map: every point of `X` specializes to a point of
the closed fibre. For surjectivity, let `C ⊆ X₀` be open and closed, and let `m` be the maximal
ideal of `R`. The infinitesimal neighbourhoods `Y = X ×_R (R ⧸ m ^ n)` of the closed fibre have
the same underlying space, so `C` is cut out by an idempotent function `t` on `Y`. For large `n`
there is a global function `s` on `X` which has the same values as `t` at all points of `Y`
(`TauCeti.AlgebraicGeometry.exists_forall_basicOpen_sub_appTop_eq_bot`); this is a form of the
theorem on formal functions, which is proved from the Artin–Rees lemma for a finite complex of
projective modules computing the cohomology of all base changes of `𝒪_X`. The ring `Γ(X, 𝒪_X)` is
integral over `R`, so it is henselian along its Jacobson radical, which consists of the functions
vanishing at all points of `X₀`. Hence `s`, which is idempotent modulo the Jacobson radical, has the
same values on `X₀` as an idempotent `e`, and the open and closed subset of `X` where `e` is
invertible restricts to `C`. No completeness of `R` is needed.

## Main results

* `TauCeti.AlgebraicGeometry.exists_forall_basicOpen_sub_appTop_eq_bot`: functions on a deep enough
  infinitesimal neighbourhood have the same values as global functions.
* `TauCeti.AlgebraicGeometry.exists_isIdempotentElem_forall_mem_basicOpen_iff`: a global function
  with values `0` and `1` on the closed fibre has the same values there as an idempotent.
* `TauCeti.AlgebraicGeometry.bijOn_isClopen_preimage_closedFiber`: the bijection on open and closed
  subsets.
* `TauCeti.AlgebraicGeometry.bijOn_isClopen_preimage_of_isPullback`: the same for a closed fibre
  given by a cartesian square.

## References

* [Stacks Project, Tag 0A48](https://stacks.math.columbia.edu/tag/0A48), on finite étale covers of
  proper schemes over a henselian local ring.
* D. Mumford, *Abelian Varieties*, §5 (the complex computing the cohomology of all base changes).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open IsLocalRing PrimeSpectrum

universe u

namespace TauCeti.AlgebraicGeometry

section Noetherian

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **Global functions modulo `I ^ n`, up to nilpotents.** Let `X` be proper and flat over a
Noetherian ring `R`, and `I` an ideal of `R`. There is `c` such that for every `n > c`, every
global function `t` on `Y = X ×_R R ⧸ I ^ n` has the same values as the restriction to `Y` of some
global function `s` on `X`: the difference `t - s|_Y` is invertible at no point of `Y`. -/
theorem exists_forall_basicOpen_sub_appTop_eq_bot [IsProper (X ↘ Spec (.of R))]
    [Flat (X ↘ Spec (.of R))] (I : Ideal R) :
    ∃ c : ℕ, ∀ n : ℕ, c < n → ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of (R ⧸ I ^ n)))]
      {g : Y ⟶ X} (_ : IsPullback g (Y ↘ Spec (.of (R ⧸ I ^ n))) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ n)))))
      (t : Γ(Y, ⊤)), ∃ s : Γ(X, ⊤), Y.basicOpen (t - g.appTop s) = ⊥ := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.Opens := fun i ↦ (𝒰.f i).opensRange
  have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) :=
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  have hcover : ⨆ i, U i = ⊤ := 𝒰.iSup_opensRange
  let M : X.Modules := 𝟙_ X.Modules
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  obtain ⟨c, hc⟩ := exists_forall_sub_pullbackSectionsLE_mem M
    (fun y ↦ M.flat_stalk_over_base R y) (finite_cohomology_of_isProper R M) U hU hcover I
  refine ⟨c, fun n hn Y _ g H t ↦ ?_⟩
  let N := (Scheme.Modules.pullback g).obj M
  let ε := Scheme.Modules.pullbackObjUnitIso g
  obtain ⟨s, hs⟩ := hc n hn H (ε.inv.app ⊤ t)
  refine ⟨s, eq_bot_iff.mpr fun y hy ↦ ?_⟩
  have hs' : ε.inv.app ⊤ (g.appTop s) = g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s := by
    have h : g.appLE ⊤ ⊤ g.preimage_top.ge = g.appTop := g.appLE_eq_app
    rw [← h]
    exact g.pullbackObjUnitIso_inv_app_appLE ⊤ g.preimage_top.ge s
  have hN : Y.basicOpen (t - g.appTop s) =
      N.nonvanishingLocus (ε.inv.app ⊤ t - g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s) := by
    rw [← hs']
    exact (nonvanishingLocus_unit _).symm.trans ((nonvanishingLocus_hom_app ε.symm _).symm.trans
      (congrArg _ (map_sub (ε.inv.app ⊤).hom t (g.appTop s))))
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover.ge (Set.mem_univ (g y)))
  have h₀ := N.nonvanishingLocus_eq_bot_of_mem_smul_top (Ideal.map_mk_pow_le_nilradical I n) (hs i)
  rw [nonvanishingLocus_map] at h₀
  exact h₀.le ⟨hi, hN.le hy⟩

end Noetherian

variable {R : Type u} [CommRing R] [HenselianLocalRing R] {X : Scheme.{u}}

/-- **Lifting functions with values `0` and `1` on the closed fibre to idempotents.** Let `X` be
universally closed over a henselian local ring `R`, and `s` a global function on `X` such that at
every point of the closed fibre one of `s` and `1 - s` is not invertible, that is, `s` has the value
`0` or `1`. Then there is an idempotent global function on `X` which is invertible at the same
points of the closed fibre as `s`. -/
theorem exists_isIdempotentElem_forall_mem_basicOpen_iff (f : X ⟶ Spec (.of R))
    [UniversallyClosed f] {s : Γ(X, ⊤)}
    (hs : ∀ x, f x = closedPoint R → x ∈ X.basicOpen s → x ∉ X.basicOpen (1 - s)) :
    ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧
      ∀ x, f x = closedPoint R → (x ∈ X.basicOpen e ↔ x ∈ X.basicOpen s) := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have : UniversallyClosed (X ↘ Spec (.of R)) := ‹UniversallyClosed f›
  -- `s * s - s` is invertible at no point of the closed fibre, that is, it lies in the Jacobson
  -- radical of the ring `A` of global functions on `X`, which is integral over `R`.
  let A := Γ(X, ⊤)
  have hA : ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.IsIntegral := by
    have h := isIntegral_baseRingToGlobalSections X R
    rw [← CommRingCat.hom_ofHom (baseRingToGlobalSections R X), ofHom_baseRingToGlobalSections] at h
    exact h
  have hjac := mem_ringJacobson_iff_forall_notMem_basicOpen f f.isClosedMap hA
  have hs' : s * s - s ∈ Ring.jacobson A := by
    refine (hjac _).mpr fun x hx ↦ ?_
    rw [show s * s - s = -1 * (s * (1 - s)) by ring, X.basicOpen_mul, X.basicOpen_mul]
    exact fun h ↦ hs x hx h.2.1 h.2.2
  -- `A` is henselian along its Jacobson radical, so `s` is congruent to an idempotent `e`.
  have : HenselianRing A (Ring.jacobson A) := by
    let := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.toAlgebra
    have : Algebra.IsIntegral R A := ⟨hA⟩
    rw [← Ring.radical_map_maximalIdeal_eq_jacobson R A]
    infer_instance
  obtain ⟨e, he, hes⟩ := HenselianRing.exists_isIdempotentElem_sub_mem _ hs'
  refine ⟨e, he, fun x hx ↦ ?_⟩
  have h₀ : x ∉ X.basicOpen (e - s) := (hjac _).mp hes x hx
  have h₁ := X.basicOpen_add_le (e - s) s
  have h₂ := X.basicOpen_add_le (-1 * (e - s)) e
  rw [sub_add_cancel] at h₁
  rw [neg_one_mul, neg_sub, sub_add_cancel, ← neg_sub, ← neg_one_mul, X.basicOpen_mul] at h₂
  exact ⟨fun h ↦ (h₁ h).resolve_left h₀, fun h ↦ (h₂ h).resolve_left fun h ↦ h₀ h.2⟩

variable [IsNoetherianRing R]

/-- **Open and closed subsets lift from the closed fibre.** Let `X` be proper and flat over a
Noetherian henselian local ring `R`. Every open and closed subset of the closed fibre is its
intersection with an open and closed subset of `X`. -/
theorem exists_isClopen_preimage_closedFiber_eq (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f]
    {C : Set (f ⁻¹' {closedPoint R})} (hC : IsClopen C) :
    ∃ U : Set X, IsClopen U ∧ Subtype.val ⁻¹' U = C := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of R)) := ‹IsProper f›
  have : Flat (X ↘ Spec (.of R)) := ‹Flat f›
  let m := maximalIdeal R
  obtain ⟨c, hc⟩ := exists_forall_basicOpen_sub_appTop_eq_bot (X := X) m
  let ι := Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ m ^ (c + 1))))
  let Y := Limits.pullback f ι
  let g : Y ⟶ X := pullback.fst f ι
  let : Y.Over (Spec (.of (R ⧸ m ^ (c + 1)))) := ⟨pullback.snd f ι⟩
  -- The base change `Y` of `X` to `R ⧸ m ^ (c + 1)` has the closed fibre as its image.
  have hι : Set.range ι = {closedPoint R} := by
    refine (range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).trans ?_
    rw [Ideal.mk_ker, PrimeSpectrum.zeroLocus_pow _ c.succ_ne_zero]
    exact PrimeSpectrum.zeroLocus_eq_singleton _
  have hg : Set.range g = f ⁻¹' {closedPoint R} := by
    rw [← hι]
    exact Scheme.Pullback.range_fst f ι
  let q : Y → f ⁻¹' {closedPoint R} := fun y ↦ ⟨g y, hg.le ⟨y, rfl⟩⟩
  have hq : Continuous q := g.continuous.subtype_mk _
  -- An idempotent `t` on `Y` cutting out the inverse image of `C`, and a global function `s` on `X`
  -- with the same values on `Y`.
  obtain ⟨t, ht, htC⟩ := Scheme.isClopen_iff_exists_isIdempotentElem.mp (hC.preimage hq)
  obtain ⟨s, hs⟩ := hc (c + 1) c.lt_succ_self (IsPullback.of_hasPullback f ι) t
  have hsC (y : Y) : (g y ∈ X.basicOpen s ↔ q y ∈ C) ∧ (g y ∈ X.basicOpen (1 - s) ↔ q y ∉ C) := by
    have htC' : y ∈ Y.basicOpen t ↔ q y ∈ C := Set.ext_iff.mp htC y
    constructor
    · rw [← htC', ← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_basicOpen_top,
        Scheme.basicOpen_eq_of_basicOpen_sub_eq_bot hs]
    · rw [← htC', ← Scheme.mem_basicOpen_one_sub_iff_of_isIdempotentElem ht (Set.mem_univ y),
        ← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_basicOpen_top, map_sub, map_one,
        Scheme.basicOpen_eq_of_basicOpen_sub_eq_bot (r := 1 - g.appTop s) (s := 1 - t)
          (by rwa [sub_sub_sub_cancel_left])]
  obtain ⟨e, he, hes⟩ := exists_isIdempotentElem_forall_mem_basicOpen_iff f (s := s) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hg.ge hx
    rw [(hsC y).1, (hsC y).2, not_not]
    exact id
  refine ⟨X.basicOpen e, Scheme.isClopen_basicOpen_of_isIdempotentElem he, ?_⟩
  ext x
  obtain ⟨y, hy⟩ := hg.ge x.property
  obtain rfl : q y = x := Subtype.ext hy
  exact (hes _ (hg.le ⟨y, rfl⟩)).trans (hsC y).1

/-- **Open and closed subsets are determined by the closed fibre.** Let `f : X ⟶ Spec R` be a closed
map to the spectrum of a local ring, for instance a proper morphism. Two open and closed subsets of
`X` with the same intersection with the closed fibre are equal. -/
theorem injOn_isClopen_preimage_closedFiber {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (hf : IsClosedMap f) :
    Set.InjOn (fun U : Set X ↦ (Subtype.val ⁻¹' U : Set (f ⁻¹' {closedPoint R})))
      {U | IsClopen U} := by
  suffices H : ∀ {U V : Set X}, IsClopen U → IsClopen V →
      (Subtype.val ⁻¹' U : Set (f ⁻¹' {closedPoint R})) = Subtype.val ⁻¹' V → U ⊆ V from
    fun _ hU _ hV h ↦ (H hU hV h).antisymm (H hV hU h.symm)
  intro U V hU hV h x hx
  by_contra hxV
  obtain ⟨y, hxy, hy⟩ := hf.specializingMap (specializes_closedPoint (f x))
  have hyU : y ∈ U := hxy.mem_closed hU.isClosed hx
  have hyV : y ∈ Vᶜ := hxy.mem_closed hV.compl.isClosed hxV
  exact hyV ((Set.ext_iff.mp h ⟨y, hy⟩).mp hyU)

/-- **Open and closed subsets of a proper flat scheme over a henselian local ring.** Let `X` be
proper and flat over a Noetherian henselian local ring `R`. Intersection with the closed fibre is a
bijection from the open and closed subsets of `X` to those of the closed fibre. -/
theorem bijOn_isClopen_preimage_closedFiber (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] :
    Set.BijOn (fun U : Set X ↦ (Subtype.val ⁻¹' U : Set (f ⁻¹' {closedPoint R})))
      {U | IsClopen U} {C | IsClopen C} :=
  ⟨fun _ hU ↦ hU.preimage continuous_subtypeVal,
    injOn_isClopen_preimage_closedFiber f f.isClosedMap,
    fun _ hC ↦ exists_isClopen_preimage_closedFiber_eq f hC⟩

/-- **Open and closed subsets of a proper flat scheme over a henselian local ring, for a model of
the closed fibre.** Let `X` be proper and flat over a Noetherian henselian local ring `R`, and
`i : X₀ ⟶ X` its base change along a closed immersion `t : T ⟶ Spec R` whose image is the closed
point, for instance the closed fibre. Then `U ↦ i ⁻¹' U` is a bijection from the open and closed
subsets of `X` to those of `X₀`. -/
theorem bijOn_isClopen_preimage_of_isPullback {f : X ⟶ Spec (.of R)} [IsProper f] [Flat f]
    {T X₀ : Scheme.{u}} {i : X₀ ⟶ X} {f₀ : X₀ ⟶ T} {t : T ⟶ Spec (.of R)} [IsClosedImmersion t]
    (H : IsPullback i f₀ f t) (ht : Set.range t = {closedPoint R}) :
    Set.BijOn (fun U : Set X ↦ i ⁻¹' U) {U | IsClopen U} {C | IsClopen C} := by
  have : IsClosedImmersion i := MorphismProperty.of_isPullback H.flip inferInstance
  have hi : Set.range i = f ⁻¹' {closedPoint R} := by
    rw [← ht, Scheme.Pullback.range_fst_of_isPullback H]
  -- `X₀` is homeomorphic to the closed fibre.
  let e : X₀ ≃ₜ f ⁻¹' {closedPoint R} :=
    i.isClosedEmbedding.isEmbedding.toHomeomorph.trans (.setCongr hi)
  have he : Set.BijOn (fun C ↦ e ⁻¹' C) {C | IsClopen C} {C | IsClopen C} :=
    ⟨fun _ hC ↦ hC.preimage e.continuous, e.surjective.preimage_injective.injOn,
      fun C hC ↦ ⟨e.symm ⁻¹' C, hC.preimage e.symm.continuous,
        e.toEquiv.preimage_symm_preimage C⟩⟩
  exact he.comp (bijOn_isClopen_preimage_closedFiber f)

end TauCeti.AlgebraicGeometry
