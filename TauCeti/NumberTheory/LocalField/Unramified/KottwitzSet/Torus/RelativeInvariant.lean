/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.ConjInvariant
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NormCoinvariants
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.RelativeInvariant
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Torus.GaloisCohomology
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Transporter
import TauCeti.Algebra.Group.Conj
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField

/-!
# The neutral relative invariant and the Galois cohomology of tori

Let `G` be an affine group of finite type over a nonarchimedean local field `E`, and let `g` be a
strongly regular element of `G(E)` with centralizer the torus `T`. An element `g'` of `G(E)` is
stably conjugate to `g` if it is conjugate to `g` over a separable closure of `E`. There are two
invariants that compare the rational conjugacy classes of `g` and `g'`:

* the invariant `inv(g, g') ∈ H¹(E, T)`, the class of `γ ↦ y⁻¹ * γ(y)` for an element `y` with
  `y * g * y⁻¹ = g'` (`TauCeti.GaloisPoints.conjInvariant`);
* the relative invariant for `b = 1` in Kottwitz's group `B(T)`, the class of `y⁻¹ * σ(y)` for such
  an element `y` of `G(Breve E)` (`AlgHom.relativeInvariant`). Here `g'` is an element of
  `J_1(E) = G(E)`.

The map `H¹(E, T) → B(T)` carries the first to the second. The reason is that `y` can be chosen in
`G(E^{ur})`, by Steinberg's theorem on tori. The first invariant is then inflated from
`Gal(E^{ur}/E)`, and its cocycle has the value `y⁻¹ * σ(y)` at the Frobenius.

Consequently the Kottwitz map of the relative invariant identifies the rational classes in the
stable class of `g` with the image of the kernel of `H¹(E, T) → H¹(E, G)` in the coinvariants of the
cocharacters of `T`. In particular there are finitely many of them.

The group `G` need not be reductive or connected, and `E` can have any characteristic.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.rationalPointsEquiv`: the isomorphism of `G(E)` with `J_1(E)`.
* `WithConv.IsStronglyRegular.stableClassesEquivCoinvariants`: the rational classes in the stable
  class of `g`, inside the coinvariants of the cocharacters of `T`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSet_conjInvariant`: the comparison of the
  two invariants for elements that are conjugate over `E^{ur}`. Here `g` is arbitrary.
* `WithConv.IsStronglyRegular.galoisH1ToKottwitzSet_conjInvariant`: the comparison for stably
  conjugate elements.
* `WithConv.IsStronglyRegular.isConj_rationalPointsEquiv_iff`: stably conjugate elements are the
  elements that are conjugate over `Breve E`.
* `WithConv.IsStronglyRegular.finite_conjClasses_map_eq`: the stable class of `g` contains finitely
  many rational classes.

## References

* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §4.1.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §1.3.3.
* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Definition 3.2.2.
-/

public section

open AlgHom TauCeti.HopfIdeal ValuativeRel WithConv

namespace TauCeti.MaxUnramifiedCompletion

universe u

section RationalPoints

variable (E H : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Semiring H] [HopfAlgebra E H]

/-- **The group `J_1(E)` is `G(E)`.** Extension of scalars identifies `G(E)` with the twisted
centralizer of `1` for the Frobenius of `Breve E`. -/
noncomputable def rationalPointsEquiv : WithConv (H →ₐ[E] E) ≃*
    AlgHom.twistedCentralizer (frobenius E : Breve E →ₐ[E] Breve E)
      (1 : WithConv (H →ₐ[E] Breve E)) :=
  twistedCentralizerOneEquiv fun _ ↦ frobenius_eq_self_iff.1

variable {E H}

/-- The identification of `G(E)` with `J_1(E)` is extension of scalars. -/
@[simp]
theorem coe_rationalPointsEquiv_apply (x : WithConv (H →ₐ[E] E)) :
    (rationalPointsEquiv E H x : WithConv (H →ₐ[E] Breve E)) =
      mapValue (Algebra.ofId E (Breve E)) x :=
  coe_twistedCentralizerOneEquiv_apply _ x

/-- The rational point of an element of `J_1(E)` extends to that element. -/
theorem mapValue_rationalPointsEquiv_symm
    (x : AlgHom.twistedCentralizer (frobenius E : Breve E →ₐ[E] Breve E)
      (1 : WithConv (H →ₐ[E] Breve E))) :
    mapValue (Algebra.ofId E (Breve E)) ((rationalPointsEquiv E H).symm x) = x :=
  mapValue_twistedCentralizerOneEquiv_symm _ x

end RationalPoints

section Comparison

variable {E H : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
  [ContinuousSMul Gal(Unramified E/E) (GaloisPoints E H (Unramified E))]
  {g g' : WithConv (H →ₐ[E] E)}

/-- **The invariant over `E^{ur}` and the relative invariant.** Let `g` and `g'` in `G(E)` be
conjugate over `E^{ur}`. The map from the cohomology of `Gal(E^{ur}/E)` to `B(Z)`, for the
centralizer `Z` of `g`, sends the invariant `inv(g, g')` to the relative invariant for `b = 1`. -/
theorem nonabelianH1ToKottwitzSet_conjInvariant
    (h : IsConj (mapValue (Algebra.ofId E (Unramified E)) g)
      (mapValue (Algebra.ofId E (Unramified E)) g'))
    (h' : IsConj (mapValue (Algebra.ofId E (Breve E)) g) (rationalPointsEquiv E H g')) :
    nonabelianH1ToKottwitzSet E (CommHopfAlgCat.quotient (.of E H) (pointCentralizer {g}))
      (GaloisPoints.conjInvariant g g' h) = relativeInvariant (rationalPointsEquiv E H g') h' := by
  obtain ⟨y, hy⟩ := isConj_iff.1 h
  obtain ⟨c, hc⟩ := GaloisPoints.exists_cocycle_map_mkPointCentralizer_eq hy
  rw [GaloisPoints.conjInvariant_eq_mk h hy hc, nonabelianH1ToKottwitzSet_mk]
  refine (relativeInvariant_eq_mk h'
    (y := mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E)) y) ?_ ?_).symm
  · simpa only [map_mul, map_inv, mapValue_mapValue_ofId, coe_rationalPointsEquiv_apply] using
      congrArg (mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E))) hy
  · have hc' := hc (unramifiedFrobenius E)
    rw [← MulEquiv.apply_symm_apply (GaloisPoints.equiv E _ (Unramified E)) (c _),
      GaloisPoints.map_equiv, GaloisPoints.smul_equiv, ← map_inv, ← map_mul,
      EmbeddingLike.apply_eq_iff_eq] at hc'
    rw [BialgHom.mapDomain_mapValue_apply, hc', map_mul, map_inv,
      mul_one (M := WithConv (H →ₐ[E] Breve E)), mapValue_frobenius_mapValue_unramified]

end Comparison

end TauCeti.MaxUnramifiedCompletion

namespace WithConv.IsStronglyRegular

open TauCeti TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [Algebra.FiniteType E H]
  {g g' : WithConv (H →ₐ[E] E)} (hg : IsStronglyRegular g)

include hg in
/-- **Stable conjugacy in `G(E)`.** For a strongly regular `g`, an element `g'` of `G(E)` is
conjugate to `g` over `Breve E` exactly when it is conjugate to `g` over a separable closure of
`E`. -/
theorem isConj_rationalPointsEquiv_iff :
    IsConj (mapValue (Algebra.ofId E (Breve E)) g) (rationalPointsEquiv E H g') ↔
      IsConj (mapValue (Algebra.ofId E (SeparableClosure E)) g)
        (mapValue (Algebra.ofId E (SeparableClosure E)) g') := by
  have := hg.smooth_quotient_pointCentralizer
  rw [coe_rationalPointsEquiv_apply]
  exact ⟨fun h ↦ HopfAlgebra.isConj_mapValue_of_isSepClosed (Breve E) h _,
    hg.isConj_mapValue_of_isConj_mapValue (Breve E) 𝒪[Breve E] _⟩

/-- **The neutral relative invariant comes from Galois cohomology.** Let `g` in `G(E)` be strongly
regular with centralizer the torus `T`, and let `g'` in `G(E)` be stably conjugate to `g`. The map
`H¹(E, T) → B(T)` sends the invariant `inv(g, g')` to the relative invariant of `g'` for `b = 1`.
The hypothesis `h'` is equivalent to `h` by `isConj_rationalPointsEquiv_iff`. -/
theorem galoisH1ToKottwitzSet_conjInvariant
    (h : IsConj (mapValue (Algebra.ofId E (SeparableClosure E)) g)
      (mapValue (Algebra.ofId E (SeparableClosure E)) g'))
    (h' : IsConj (mapValue (Algebra.ofId E (Breve E)) g) (rationalPointsEquiv E H g')) :
    galoisH1ToKottwitzSet hg.centralizerTorus (GaloisPoints.conjInvariant g g' h) =
      relativeInvariant (rationalPointsEquiv E H g') h' := by
  have hur := hg.isConj_mapValue_of_isConj_mapValue (Unramified E) 𝒪[Unramified E] _ h
  have τ : Unramified E →ₐ[E] SeparableClosure E := IsSepClosed.lift
  rw [← GaloisPoints.infl_conjInvariant τ hur, ← nonabelianH1ToKottwitzSet_conjInvariant hur h']
  exact galoisH1ToKottwitzSet_infl hg.centralizerTorus τ _

include hg in
/-- **The stable class of a strongly regular element of `G(E)` is a finite union of rational
conjugacy classes.** -/
theorem finite_conjClasses_map_eq :
    Finite {q : ConjClasses (WithConv (H →ₐ[E] E)) //
      ConjClasses.map (mapValue (Algebra.ofId E (SeparableClosure E))) q =
        .mk (mapValue (Algebra.ofId E (SeparableClosure E)) g)} :=
  have : Finite (GaloisH1 E (CommHopfAlgCat.quotient (.of E H) (pointCentralizer {g}))) :=
    inferInstanceAs (Finite (GaloisH1 E hg.centralizerTorus.obj))
  .of_equiv _ (GaloisPoints.conjClassesEquivKerMap (SeparableClosure E) g).symm

variable {M L : Type u} [Field M] [Algebra E M] [Normal E M] [FiniteDimensional E M]
  [Field L] [Algebra E L] [Algebra (Breve E) L] [IsScalarTower E (Breve E) L]
  [FiniteDimensional (Breve E) L] [IsGalois (Breve E) L] [Algebra M L] [IsScalarTower E M L]
  (hsplit : MultiplicativeType.SplitsOver E M hg.centralizerTorus.obj)
  (hφ : ∃ φ : L ≃ₐ[E] L, ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))

/-- **The rational classes in the stable class of `g`** correspond to the image of the kernel of
`H¹(E, T) → H¹(E, G)` in the coinvariants of `Gal(M/E)` on the cocharacters of `T` over `M`. The
class of `g'` corresponds to the value of the Kottwitz map at the relative invariant of `g'` for
`b = 1`. -/
noncomputable def stableClassesEquivCoinvariants :
    {q : ConjClasses (WithConv (H →ₐ[E] E)) //
      ConjClasses.map (mapValue (Algebra.ofId E (SeparableClosure E))) q =
        .mk (mapValue (Algebra.ofId E (SeparableClosure E)) g)} ≃
    (fun z ↦ torusNormKottwitzMulEquiv hsplit hφ (galoisH1ToKottwitzSet hg.centralizerTorus z)) ''
      {z | GaloisH1.map (mkPointCentralizer {g}) z = 1} :=
  (GaloisPoints.conjClassesEquivKerMap (SeparableClosure E) g).trans <|
    (Equiv.subtypeEquivRight fun z ↦
      iff_of_eq (congrArg (· = 1) (congrFun (GaloisH1.map_def _) z).symm)).trans <|
    Equiv.Set.image
      (fun z ↦ torusNormKottwitzMulEquiv hsplit hφ (galoisH1ToKottwitzSet hg.centralizerTorus z))
      {z | GaloisH1.map (mkPointCentralizer {g}) z = 1}
      ((torusNormKottwitzMulEquiv hsplit hφ).injective.comp (galoisH1ToKottwitzSet_injective _))

/-- The bijection `stableClassesEquivCoinvariants` sends the class of `g'` to the value of the
Kottwitz map at the relative invariant of `g'` for `b = 1`. -/
theorem coe_stableClassesEquivCoinvariants_mk
    (hq : ConjClasses.map (mapValue (Algebra.ofId E (SeparableClosure E))) (.mk g') =
        .mk (mapValue (Algebra.ofId E (SeparableClosure E)) g))
    (h' : IsConj (mapValue (Algebra.ofId E (Breve E)) g) (rationalPointsEquiv E H g')) :
    (hg.stableClassesEquivCoinvariants hsplit hφ ⟨.mk g', hq⟩ : Multiplicative _) =
      torusNormKottwitzMulEquiv hsplit hφ (relativeInvariant (rationalPointsEquiv E H g') h') := by
  rw [← hg.galoisH1ToKottwitzSet_conjInvariant (by
    rwa [ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm] at hq) h',
    ← GaloisPoints.coe_conjClassesEquivKerMap_mk hq]
  -- The other two bijections in the definition do not change the underlying cohomology class.
  rfl

end WithConv.IsStronglyRegular
