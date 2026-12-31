/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.ConjInvariant
public import TauCeti.Algebra.Group.Conj
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NormCoinvariants
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.RelativeInvariant
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Torus.GaloisCohomology
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Transporter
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
`G(E^{ur})`, because `H¹(E^{ur}, T)` is trivial by a theorem of Steinberg, for perfect `E^{ur}`, and
of Borel and Springer in general. The first invariant is then inflated from `Gal(E^{ur}/E)`, and its
cocycle has the value `y⁻¹ * σ(y)` at the Frobenius. The comparison over `E^{ur}` holds for an
arbitrary `g` (`TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSet_conjInvariant`).

Consequently the Kottwitz map of the relative invariant identifies the rational classes in the
stable class of `g` with the image of the kernel of `H¹(E, T) → H¹(E, G)` in the coinvariants of the
cocharacters of `T`. In particular there are finitely many of them.

The group `G` need not be reductive or connected, and `E` can have any characteristic.

The invariants take values in the cohomology and in the Kottwitz set of the centralizer of `g`, with
coordinate ring `CommHopfAlgCat.quotient (.of E H) (pointCentralizer {g})`. The results on tori are
applied to `WithConv.IsStronglyRegular.centralizerTorus`, which has this coordinate ring by
definition. The statements below use this definitional equality.

## Main definitions

* `WithConv.IsStronglyRegular.conjClassesEquivImageCoinvariants`: the bijection from the rational
  classes in the stable class of `g` to the image of the kernel of `H¹(E, T) → H¹(E, G)` in the
  coinvariants of the cocharacters of `T`.

## Main results

* `WithConv.IsStronglyRegular.galoisH1ToKottwitzSet_conjInvariant`: the comparison of the two
  invariants for stably conjugate elements.
* `WithConv.IsStronglyRegular.isConj_rationalPointsEquivTwistedCentralizer_iff`: stably conjugate
  elements are the elements that are conjugate over `Breve E`.
* `WithConv.IsStronglyRegular.finite_conjClasses_map_eq`: the stable class of `g` contains finitely
  many rational classes.

## References

* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §4.1.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §1.3.3.
* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Definition 3.2.2.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, Theorem 1.9.
* A. Borel and T. A. Springer, *Rationality properties of linear algebraic groups II*, Tôhoku
  Math. J. 20 (1968), 443–497, §8.6.
-/

public section

open AlgHom TauCeti.HopfIdeal ValuativeRel WithConv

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
theorem isConj_rationalPointsEquivTwistedCentralizer_iff :
    IsConj (mapValue (Algebra.ofId E (Breve E)) g) (rationalPointsEquivTwistedCentralizer E H g') ↔
      IsConj (mapValue (Algebra.ofId E (SeparableClosure E)) g)
        (mapValue (Algebra.ofId E (SeparableClosure E)) g') := by
  have := hg.smooth_quotient_pointCentralizer
  rw [coe_rationalPointsEquivTwistedCentralizer_apply]
  exact ⟨fun h ↦ HopfAlgebra.isConj_mapValue_of_isSepClosed (Breve E) h _,
    hg.isConj_mapValue_of_isConj_mapValue (Breve E) 𝒪[Breve E] _⟩

/-- **The neutral relative invariant comes from Galois cohomology.** Let `g` in `G(E)` be strongly
regular with centralizer the torus `T`, and let `g'` in `G(E)` be stably conjugate to `g`. The map
`H¹(E, T) → B(T)` sends the invariant `inv(g, g')` to the relative invariant of `g'` for `b = 1`.
The elements are conjugate over `Breve E` by `isConj_rationalPointsEquivTwistedCentralizer_iff`. -/
theorem galoisH1ToKottwitzSet_conjInvariant
    (h : IsConj (mapValue (Algebra.ofId E (SeparableClosure E)) g)
      (mapValue (Algebra.ofId E (SeparableClosure E)) g')) :
    galoisH1ToKottwitzSet hg.centralizerTorus (GaloisPoints.conjInvariant g g' h) =
      relativeInvariant (rationalPointsEquivTwistedCentralizer E H g')
        (hg.isConj_rationalPointsEquivTwistedCentralizer_iff.2 h) := by
  have hur := hg.isConj_mapValue_of_isConj_mapValue (Unramified E) 𝒪[Unramified E] _ h
  have τ : Unramified E →ₐ[E] SeparableClosure E := IsSepClosed.lift
  rw [← GaloisPoints.infl_conjInvariant τ hur, ← nonabelianH1ToKottwitzSet_conjInvariant hur]
  -- The coordinate ring of `hg.centralizerTorus` is by definition the one of the centralizer.
  exact galoisH1ToKottwitzSet_infl hg.centralizerTorus τ _

include hg in
/-- **The stable class of a strongly regular element of `G(E)` is a finite union of rational
conjugacy classes.** -/
theorem finite_conjClasses_map_eq :
    Finite {q : ConjClasses (WithConv (H →ₐ[E] E)) //
      ConjClasses.map (mapValue (Algebra.ofId E (SeparableClosure E))) q =
        .mk (mapValue (Algebra.ofId E (SeparableClosure E)) g)} :=
  have : Finite (GaloisH1 E (CommHopfAlgCat.quotient (.of E H) (pointCentralizer {g}))) :=
    -- The coordinate ring of `hg.centralizerTorus` is by definition the one of the centralizer.
    inferInstanceAs (Finite (GaloisH1 E hg.centralizerTorus.obj))
  .of_equiv _ (GaloisPoints.conjClassesEquivKerMap (SeparableClosure E) g).symm

variable {M L : Type u} [Field M] [Algebra E M] [Normal E M] [FiniteDimensional E M]
  [Field L] [Algebra E L] [Algebra (Breve E) L] [IsScalarTower E (Breve E) L]
  [FiniteDimensional (Breve E) L] [IsGalois (Breve E) L] [Algebra M L] [IsScalarTower E M L]
  (hsplit : MultiplicativeType.SplitsOver E M hg.centralizerTorus.obj)
  (hφ : ∃ φ : L ≃ₐ[E] L, ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))

/-- **The rational classes in the stable class of `g`** correspond to the image of the kernel of
`H¹(E, T) → H¹(E, G)` in the coinvariants of `Gal(M/E)` on the cocharacters of `T` over `M`. Here
`M` is a finite normal extension of `E` that splits `T`. The Kottwitz map
`TauCeti.torusNormKottwitzMulEquiv` is computed in a finite Galois extension `L` of `Breve E` that
contains `M` and to which Frobenius extends. The class of `g'` corresponds to the value of the
Kottwitz map at the relative invariant of `g'` for `b = 1`. -/
noncomputable def conjClassesEquivImageCoinvariants :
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

/-- The bijection `conjClassesEquivImageCoinvariants` sends the class of `g'` to the value of the
Kottwitz map at the relative invariant of `g'` for `b = 1`. -/
@[simp]
theorem coe_conjClassesEquivImageCoinvariants_mk
    (hq : ConjClasses.map (mapValue (Algebra.ofId E (SeparableClosure E))) (.mk g') =
        .mk (mapValue (Algebra.ofId E (SeparableClosure E)) g)) :
    (hg.conjClassesEquivImageCoinvariants hsplit hφ ⟨.mk g', hq⟩ : Multiplicative _) =
      torusNormKottwitzMulEquiv hsplit hφ
        (relativeInvariant (rationalPointsEquivTwistedCentralizer E H g')
          (hg.isConj_rationalPointsEquivTwistedCentralizer_iff.2
            (ConjClasses.map_mk_eq_mk_iff_isConj.1 hq))) := by
  rw [← hg.galoisH1ToKottwitzSet_conjInvariant (ConjClasses.map_mk_eq_mk_iff_isConj.1 hq),
    ← GaloisPoints.coe_conjClassesEquivKerMap_mk hq]
  -- The bijection is a composite of three. The last two are `Equiv.subtypeEquivRight`, which does not
  -- change the cohomology class, and `Equiv.Set.image`, which applies the map to it. Their evaluation
  -- lemmas do not rewrite here, since the types mention both the centralizer and
  -- `hg.centralizerTorus`, whose coordinate rings are equal only by unfolding the latter.
  rfl

end WithConv.IsStronglyRegular
