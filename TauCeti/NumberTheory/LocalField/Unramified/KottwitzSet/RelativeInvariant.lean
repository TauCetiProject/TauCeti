/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.ConjInvariant
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj.RelativeInvariant
public import TauCeti.Algebra.AlgebraicGroup.Torus.StronglyRegular
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.GaloisCohomology
public import TauCeti.NumberTheory.LocalField.Unramified.Points
import TauCeti.Algebra.Group.Conj
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField

/-!
# Relative invariants of stably conjugate elements in Kottwitz's set

Let `G` be an affine group of finite type over a nonarchimedean local field `E`, let `b` be an
element of `G(Breve E)`, and let `J_b(E)` be its twisted centralizer for the Frobenius `σ`. Let `g`
be a strongly regular element of `G(E)` with centralizer the torus `T`.

An element `x` of `J_b(E)` is *stably conjugate* to `g` if it is conjugate to `g` over an
algebraically closed extension `Ω` of `Breve E`. By Steinberg's theorem on tori, `x` is then of the
form `y * g * y⁻¹` for an element `y` of `G(Breve E)`. This gives the relative invariant of `x`, the
class of `y⁻¹ * b * σ(y)` in Kottwitz's set `B(T)`. The relative invariants identify the conjugacy
classes of `J_b(E)` that are stably conjugate to `g` with the fibre of `B(T) → B(G)` over the class
of `b`. The fibre can be empty.

The relative invariant is `AlgHom.relativeInvariant` for the Frobenius of `Breve E`, and its
properties are proved in `TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj.RelativeInvariant`. The
group `J_b(E)` is the group of `E`-points of the affine group
`TauCeti.MaxUnramifiedCompletion.sigmaCentralizer b`. The statements do not assume that `b` is basic
or that `G` is reductive, and `Ω` can be any nonzero `Breve E`-algebra.

For `b = 1` the group `J_b(E)` is `G(E)`. If `g'` in `G(E)` is conjugate to `g` over the maximal
unramified extension `E^{ur}`, its relative invariant comes from a class in the cohomology of
`Gal(E^{ur}/E)`, for an arbitrary element `g` of `G(E)`.

## Main definitions

* `WithConv.IsStronglyRegular.relativeInvariantEquiv`: the bijection from the classes of `J_b(E)`
  that are stably conjugate to `g` to the fibre of `B(T) → B(G)` over the class of `b`.

## Main results

* `WithConv.IsStronglyRegular.isConj_mapValue_breve_iff`: an element of `G(Breve E)` that is
  conjugate to `g` over `Ω` is conjugate to `g` over `Breve E`.
* `WithConv.IsStronglyRegular.coe_relativeInvariantEquiv_mk`: the bijection is the relative
  invariant.
* `TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSet_conjInvariant`: for `b = 1` and
  elements that are conjugate over `E^{ur}`, the relative invariant is the image of the invariant
  `TauCeti.GaloisPoints.conjInvariant` in Galois cohomology.

## References

* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), §3.2: Lemma 3.2.1, Definition 3.2.2 and Fact 3.2.3.
* C. Fu, *Stability of elliptic Fargues–Scholze L-packets*, arXiv:2501.00652, Lemma 4.2.7.
-/

public section

open AlgHom TauCeti TauCeti.HopfIdeal TauCeti.MaxUnramifiedCompletion ValuativeRel WithConv

namespace TauCeti.MaxUnramifiedCompletion

variable {E H : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
  [ContinuousSMul Gal(Unramified E/E) (GaloisPoints E H (Unramified E))]
  {g g' : WithConv (H →ₐ[E] E)}

/-- **The invariant over `E^{ur}` and the relative invariant.** Let `g` and `g'` in `G(E)` be
conjugate over `E^{ur}`. The map from the cohomology of `Gal(E^{ur}/E)` to `B(Z)`, for the
centralizer `Z` of `g`, sends the invariant `inv(g, g')` to the relative invariant for `b = 1`. The
action of `Gal(E^{ur}/E)` on `G(E^{ur})` is assumed to be continuous, which holds if `G` is of
finite type. -/
theorem nonabelianH1ToKottwitzSet_conjInvariant
    (h : IsConj (mapValue (Algebra.ofId E (Unramified E)) g)
      (mapValue (Algebra.ofId E (Unramified E)) g')) :
    nonabelianH1ToKottwitzSet E (CommHopfAlgCat.quotient (.of E H) (pointCentralizer {g}))
      (GaloisPoints.conjInvariant g g' h) =
        relativeInvariant (rationalPointsEquivTwistedCentralizer E H g') (by
          simpa only [mapValue_mapValue_ofId, coe_rationalPointsEquivTwistedCentralizer_apply] using
            (mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E))).map_isConj h) := by
  obtain ⟨y, hy⟩ := isConj_iff.1 h
  obtain ⟨c, hc⟩ := GaloisPoints.exists_cocycle_map_mkPointCentralizer_eq hy
  rw [GaloisPoints.conjInvariant_eq_mk h hy hc, nonabelianH1ToKottwitzSet_mk]
  refine (relativeInvariant_eq_mk _
    (y := mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E)) y) ?_ ?_).symm
  · simpa only [map_mul, map_inv, mapValue_mapValue_ofId,
      coe_rationalPointsEquivTwistedCentralizer_apply] using
      congrArg (mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E))) hy
  · have hc' := hc (unramifiedFrobenius E)
    rw [← MulEquiv.apply_symm_apply (GaloisPoints.equiv E _ (Unramified E)) (c _),
      GaloisPoints.map_equiv, GaloisPoints.smul_equiv, ← map_inv, ← map_mul,
      EmbeddingLike.apply_eq_iff_eq] at hc'
    rw [BialgHom.mapDomain_mapValue_apply, hc', map_mul, map_inv,
      mul_one (M := WithConv (H →ₐ[E] Breve E)), mapValue_frobenius_mapValue_unramified]

end TauCeti.MaxUnramifiedCompletion

namespace WithConv.IsStronglyRegular

universe u v

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [Algebra.FiniteType E H]
  {g : WithConv (H →ₐ[E] E)} (hg : IsStronglyRegular g)
  (Ω : Type v) [CommRing Ω] [Nontrivial Ω] [Algebra E Ω] [Algebra (Breve E) Ω]
  [IsScalarTower E (Breve E) Ω]

include hg

/-- **Stably conjugate elements are conjugate over `Breve E`.** Let `g` in `G(E)` be strongly
regular. An element of `G(Breve E)` is conjugate to `g` over a nonzero `Breve E`-algebra `Ω`, for
instance an algebraic closure of `Breve E`, exactly when it is conjugate to `g` in `G(Breve E)`. -/
theorem isConj_mapValue_breve_iff {x : WithConv (H →ₐ[E] Breve E)} :
    IsConj (mapValue (Algebra.ofId E Ω) g) (mapValue (IsScalarTower.toAlgHom E (Breve E) Ω) x) ↔
      IsConj (mapValue (Algebra.ofId E (Breve E)) g) x :=
  hg.isConj_mapValue_iff 𝒪[Breve E] Ω

/-- **The relative invariants of stably conjugate elements.** Let `g` in `G(E)` be strongly regular
with centralizer the torus `T`. The conjugacy classes of `J_b(E)` that are conjugate to `g` over `Ω`
correspond to the elements of `B(T)` over the class of `b` in `B(G)`. The class of `y * g * y⁻¹`
corresponds to the class of `y⁻¹ * b * σ(y)`. -/
noncomputable def relativeInvariantEquiv (b : WithConv (H →ₐ[E] Breve E)) :
    {q : ConjClasses (AlgHom.twistedCentralizer (frobenius E : Breve E →ₐ[E] Breve E) b) //
      ConjClasses.map ((mapValue (IsScalarTower.toAlgHom E (Breve E) Ω)).comp
        (AlgHom.twistedCentralizer (frobenius E : Breve E →ₐ[E] Breve E) b).subtype) q =
          ConjClasses.mk (mapValue (Algebra.ofId E Ω) g)} ≃
    {c : KottwitzSet E (CommHopfAlgCat.quotient (.of E H) (pointCentralizer {g})) //
      TwistedConjClasses.mapDomain _ (mkPointCentralizer {g}) c = .mk _ b} :=
  (Equiv.subtypeEquivRight fun q ↦ by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep q
    rw [ConjClasses.map_mk, ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj,
      ConjClasses.mk_eq_mk_iff_isConj, MonoidHom.comp_apply, Subgroup.subtype_apply, isConj_comm,
      hg.isConj_mapValue_breve_iff Ω, isConj_comm]).trans
  (AlgHom.relativeInvariantEquiv _ g b)

/-- The bijection `relativeInvariantEquiv` sends the class of an element to its relative
invariant. -/
theorem coe_relativeInvariantEquiv_mk {b : WithConv (H →ₐ[E] Breve E)}
    {x : AlgHom.twistedCentralizer (frobenius E : Breve E →ₐ[E] Breve E) b}
    (h : ConjClasses.map ((mapValue (IsScalarTower.toAlgHom E (Breve E) Ω)).comp
        (AlgHom.twistedCentralizer (frobenius E : Breve E →ₐ[E] Breve E) b).subtype) (.mk x) =
          ConjClasses.mk (mapValue (Algebra.ofId E Ω) g))
    (hx : IsConj (mapValue (Algebra.ofId E (Breve E)) g) x) :
    (hg.relativeInvariantEquiv Ω b ⟨.mk x, h⟩).val = relativeInvariant x hx := by
  rw [relativeInvariantEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    ← relativeInvariant_def hx]

end WithConv.IsStronglyRegular
