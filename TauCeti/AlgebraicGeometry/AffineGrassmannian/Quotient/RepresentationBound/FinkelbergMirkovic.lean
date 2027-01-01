/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Induced
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.SchubertVariety.Basic
public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Fpqc
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The Finkelberg–Mirković bound on the loop Grassmannian

Let `G = Spec H` be a split reductive group over a field `k` with maximal torus `T`, Borel subgroup
`B`, and Weyl modules `Δ(ν)` for the dominant weights `ν`. For a dominant coweight `μ`, Finkelberg
and Mirković consider the points `(𝓔, φ)` of the affine Grassmannian, a `G`-torsor `𝓔` over `R⟦t⟧`
with a trivialization `φ` over `R⸨t⸩`, such that for all dominant `ν`

`t^⟨μ, -w₀ ν⟩ φ(𝓔(ν)) ⊆ 𝓔⁰(ν) ⊆ t^⟨μ, -ν⟩ φ(𝓔(ν))`,

where `𝓔(ν)` and `𝓔⁰(ν)` are the lattices that `𝓔` and the trivial torsor define in `Δ(ν) ⊗ R⸨t⸩`,
and `w₀` is the longest element of the Weyl group. This file defines the corresponding subfunctor
`finkelbergMirkovicBound b π ψ μ` of the loop Grassmannian `LG/L⁺G`. It is closed and stable under
the positive loop group `L⁺G`.

In positive characteristic Weyl modules are in general not simple, and the dual of `Δ(ν)` is the
module `∇(-w₀ ν)` induced from a character of the opposite Borel subgroup, not a Weyl module. We
define the bound by the conditions on the modules `∇(ν)`. If the representations induced from the
characters of the opposite Borel subgroup are finite-dimensional, these are the same conditions as
those on the Weyl modules, by `finkelbergMirkovicBound_eq_iInf_dual`. Both inclusions are part of
the definition, for all dominant `ν`.

The torus is given by the coordinate map `π : H → k[M]` of a homomorphism `D(M) → G`, the roots by a
root datum `P` with character lattice `M` and base `b`. The opposite Borel subgroup is the
dynamic parabolic subgroup `P(-ψ)` of a cocharacter `ψ`. The relations between these data are
hypotheses of the theorems that use them, the statements about orbits: `G` is smooth and connected,
the nontrivial adjoint weights are roots, `ψ` is positive on the simple roots, `D(M) → G` is a
closed immersion, and the simple reflections are induced by elements of the Weyl group of `D(M)` in
`G`. For a connected group with a system of root groups all of them except the positivity of `ψ`
follow from the root groups.

Under these hypotheses the bound contains the `L⁺G`-orbit of `t^lam` for every dominant `lam ≤ μ`.
This is because the weights of `∇(ν)`, paired with a dominant coweight, lie between those of `w₀ ν`
and `ν`. As the bound is closed, it also contains the closure of the orbit of `t^lam`, the affine
Schubert variety of `lam`. Whether the bound of `μ` equals the affine Schubert variety of `μ` is not
treated here. For `GL_n` the bounds on the exterior powers of the standard representation are
studied in `TauCeti.AlgebraicGeometry.AffineGrassmannian.Schubert.MinorBound`.

## Main definitions

* `TauCeti.HopfAlgebra.finkelbergMirkovicBound b π ψ μ`: the Finkelberg–Mirković bound of `μ`.

## Main results

* `TauCeti.HopfAlgebra.finkelbergMirkovicBound_def` and
  `TauCeti.HopfAlgebra.mem_finkelbergMirkovicBound_iff`: the bound and its points in terms of the
  bounds on the modules `∇(ν)`.
* `TauCeti.HopfAlgebra.finkelbergMirkovicBound_mono` and
  `TauCeti.HopfAlgebra.finkelbergMirkovicBound_mono_of_rootLE`: the bound is monotone in `μ`.
* `TauCeti.HopfAlgebra.isClosedSubfunctor_finkelbergMirkovicBound`: the bound is closed.
* `TauCeti.HopfAlgebra.positiveLoopPerm_mem_finkelbergMirkovicBound_iff`: stability under `L⁺G`.
* `TauCeti.HopfAlgebra.isConstantLoopStable_finkelbergMirkovicBound`: stability under constant
  loops.
* `TauCeti.HopfAlgebra.finkelbergMirkovicBound_eq_iInf_dual`: the definition by Weyl modules.
* `TauCeti.HopfAlgebra.positiveLoopOrbit_loopPoint_le_finkelbergMirkovicBound_iff`: the orbits of
  dominant cocharacters in the bound.
* `TauCeti.HopfAlgebra.positiveLoopOrbit_loopPoint_le_finkelbergMirkovicBound_of_rootLE`: the bound
  of `μ` contains the orbit of `t^lam` if `lam` is dominant and `lam ≤ μ`.
* `TauCeti.HopfAlgebra.positiveLoopOrbitClosure_loopPoint_le_finkelbergMirkovicBound_of_rootLE`: it
  then also contains the closure of this orbit.
* `positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound_of_rootLE`, in the
  namespace `TauCeti.SplitMaximalTorus.RootGroups`: the same for a group with a system of root
  groups. The case `lam = μ` is
  `positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound`, and
  `exists_positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound` provides a
  suitable `ψ`.

## References

* M. Finkelberg and I. Mirković, *Semi-infinite flags. I. Case of global curve `P¹`*, in
  *Differential Topology, Infinite-Dimensional Lie Algebras, and Applications*, Amer. Math. Soc.
  Transl. Ser. 2, 194 (1999), 81–112, §§10.2–10.3.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, Definition 4.2.6 and Remark 4.2.8.
-/

public section

open CategoryTheory Opposite RootPairing TauCeti.Cocharacter TauCeti.DiagonalizableGroup
  TauCeti.FunctorOfPoints
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u

noncomputable section

variable {k H M : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [AddCommGroup M]
  {ι N : Type*} [Finite ι] [AddCommGroup N] {P : RootPairing ι ℤ M N} [P.IsReduced]

/-- **The Finkelberg–Mirković bound of a coweight `μ`.** The points of `Gr_G` which satisfy, for
every dominant weight `ν` and every character `χ` of the opposite Borel subgroup `P(-ψ)` that
restricts to `ν`, the bounds `⟨w₀ ν, μ⟩` and `-⟨ν, μ⟩` on the dual Weyl module `∇(ν)`, the
representation induced from `χ`. For the class of a loop `g` and a finite-dimensional `∇(ν)` with
`Λ = ∇(ν) ⊗ R⟦t⟧` this says that `t^(-⟨w₀ ν, μ⟩) gΛ ⊆ Λ ⊆ t^(-⟨ν, μ⟩) gΛ`.

The definition uses `∇(ν)` because it needs no finiteness. For finite-dimensional `∇(ν)` it agrees
with the definition by the Weyl modules `Δ(ν) = ∇(-w₀ ν)*`, see
`finkelbergMirkovicBound_eq_iInf_dual`. -/
def finkelbergMirkovicBound (b : P.Base) (π : H →ₐc[k] MonoidAlgebra k (Multiplicative M))
    (ψ : Multiplicative M →* Multiplicative ℤ) (μ : N) : Subfunctor (loopGrassmannian k H).obj :=
  ⨅ (ν : M) (_ : ν ∈ dominantChamber P b)
    (χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal))
    (_ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single (.ofAdd ν) 1),
    representationBound k H (π.oppositeParabolicInduced ψ χ)
      (P.toLinearMap (longestElement P b • ν) μ) (-P.toLinearMap ν μ)

variable {b : P.Base} {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  {ψ : Multiplicative M →* Multiplicative ℤ} {μ lam : N}

variable (b π ψ μ) in
/-- The Finkelberg–Mirković bound of `μ` is the intersection of the bounds on all dual Weyl modules
`∇(ν)` of dominant weights `ν`. -/
theorem finkelbergMirkovicBound_def :
    finkelbergMirkovicBound b π ψ μ = ⨅ (ν : M) (_ : ν ∈ dominantChamber P b)
      (χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal))
      (_ : Bialgebra.Quotient.liftBialgHom _ π
        (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹) χ.val =
          MonoidAlgebra.single (.ofAdd ν) 1),
      representationBound k H (π.oppositeParabolicInduced ψ χ)
        (P.toLinearMap (longestElement P b • ν) μ) (-P.toLinearMap ν μ) :=
  (rfl)

/-- A point satisfies the Finkelberg–Mirković bound of `μ` when it satisfies the bounds on all dual
Weyl modules `∇(ν)` of dominant weights `ν`. -/
theorem mem_finkelbergMirkovicBound_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {z : (loopGrassmannian k H).obj.obj A} :
    z ∈ (finkelbergMirkovicBound b π ψ μ).obj A ↔ ∀ ν ∈ dominantChamber P b,
      ∀ χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal),
        Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
          χ.val = MonoidAlgebra.single (.ofAdd ν) 1 →
        z ∈ (representationBound k H (π.oppositeParabolicInduced ψ χ)
          (P.toLinearMap (longestElement P b • ν) μ) (-P.toLinearMap ν μ)).obj A := by
  simp [finkelbergMirkovicBound_def]

variable (π ψ) in
/-- The Finkelberg–Mirković bound of `lam` is contained in that of `μ` if `⟨ν, lam⟩ ≤ ⟨ν, μ⟩` for
all dominant weights `ν`. -/
theorem finkelbergMirkovicBound_mono
    (h : ∀ ν ∈ dominantChamber P b, P.toLinearMap ν lam ≤ P.toLinearMap ν μ) :
    finkelbergMirkovicBound b π ψ lam ≤ finkelbergMirkovicBound b π ψ μ := by
  have := b.flip.isReduced
  simp_rw [finkelbergMirkovicBound_def]
  refine iInf₂_mono fun ν hν ↦ iInf₂_mono fun χ _ ↦
    representationBound_anti k H _ ?_ (neg_le_neg (h ν hν))
  -- The bound for `w₀ ν` is that for the dominant weight `-w₀ ν`.
  simpa using h _ (neg_smul_mem_dominantChamber_longestElement hν)

variable (π ψ) in
/-- The Finkelberg–Mirković bound of `lam` is contained in that of `μ` if `μ - lam` is a sum of
simple coroots. -/
theorem finkelbergMirkovicBound_mono_of_rootLE (h : P.flip.rootLE b.flip lam μ) :
    finkelbergMirkovicBound b π ψ lam ≤ finkelbergMirkovicBound b π ψ μ :=
  finkelbergMirkovicBound_mono π ψ fun ν hν ↦
    P.flip.map_le_map_of_rootLE b.flip (P.toLinearMap ν).toAddMonoidHom
      (fun i hi ↦ by simpa using (mem_dominantChamber P b ν).mp hν i hi) h

variable (b π ψ μ) in
/-- **The Finkelberg–Mirković bound is a closed subfunctor of the loop Grassmannian.** -/
theorem isClosedSubfunctor_finkelbergMirkovicBound :
    IsClosedSubfunctor (finkelbergMirkovicBound b π ψ μ) := by
  rw [finkelbergMirkovicBound_def]
  exact .iInf fun _ ↦ .iInf fun _ ↦ .iInf fun _ ↦ .iInf fun _ ↦
    isClosedSubfunctor_representationBound k H _ _ _

variable (b π ψ μ) in
/-- The Finkelberg–Mirković bound is an fpqc sheaf. -/
theorem isSheaf_finkelbergMirkovicBound : Presieve.IsSheaf (CommAlgCat.fpqcTopology k)
    (finkelbergMirkovicBound b π ψ μ).toFunctor :=
  (isClosedSubfunctor_finkelbergMirkovicBound b π ψ μ).isSheaf_of_le le_rfl
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property)

/-- The Finkelberg–Mirković bound is stable under positive loops. -/
@[simp]
theorem positiveLoopPerm_mem_finkelbergMirkovicBound_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (p : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) {z : (loopGrassmannian k H).obj.obj A} :
    positiveLoopPerm k H A p z ∈ (finkelbergMirkovicBound b π ψ μ).obj A ↔
      z ∈ (finkelbergMirkovicBound b π ψ μ).obj A := by
  simp_rw [mem_finkelbergMirkovicBound_iff, positiveLoopPerm_mem_representationBound_iff]

variable (b π ψ μ) in
/-- The Finkelberg–Mirković bound is stable under constant loops. -/
theorem isConstantLoopStable_finkelbergMirkovicBound {K : Type*} [Semiring K]
    [_root_.Bialgebra k K] (π' : H →ₐc[k] K) :
    IsConstantLoopStable π' (finkelbergMirkovicBound b π ψ μ) :=
  isConstantLoopStable_of_forall_positiveLoopPerm_mem π' fun g _ hz ↦
    (positiveLoopPerm_mem_finkelbergMirkovicBound_iff g).mpr hz

attribute [local instance] Comodule.dual in
/-- **The Finkelberg–Mirković bound in terms of Weyl modules.** Let the representations induced from
the characters of the opposite Borel subgroup be finite-dimensional. For a dominant weight `ν` the
Weyl module `Δ(ν)` is the dual of `∇(-w₀ ν)`. A point satisfies the bound of `μ` exactly when it
satisfies the bounds `⟨w₀ ν, μ⟩` and `-⟨ν, μ⟩` on `Δ(ν)` for all dominant `ν`. -/
theorem finkelbergMirkovicBound_eq_iInf_dual
    [∀ χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal),
      Module.Finite k (π.oppositeParabolicInduced ψ χ)] :
    finkelbergMirkovicBound b π ψ μ = ⨅ (ν : M) (_ : ν ∈ dominantChamber P b)
      (χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal))
      (_ : Bialgebra.Quotient.liftBialgHom _ π
        (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹) χ.val =
          MonoidAlgebra.single (.ofAdd (-(longestElement P b • ν))) 1),
      representationBound k H (Module.Dual k (π.oppositeParabolicInduced ψ χ))
        (P.toLinearMap (longestElement P b • ν) μ) (-P.toLinearMap ν μ) := by
  have := b.flip.isReduced
  simp_rw [finkelbergMirkovicBound_def, representationBound_dual]
  -- Both sides agree after the substitution `ν ↦ -w₀ ν`, an involution of the dominant weights.
  refine (Function.Involutive.surjective fun ν ↦ ?_).iInf_congr (fun ν ↦ -(longestElement P b • ν))
    fun ν ↦ ?_
  · simp [smul_smul_longestElement]
  · have hν : -(longestElement P b • ν) ∈ dominantChamber P b ↔ ν ∈ dominantChamber P b :=
      ⟨fun h ↦ by simpa [smul_smul_longestElement] using
        neg_smul_mem_dominantChamber_longestElement h, neg_smul_mem_dominantChamber_longestElement⟩
    simp only [hν, smul_neg, smul_smul_longestElement, neg_neg, map_neg, LinearMap.neg_apply]

/-! ### The orbits of cocharacters

The theorems of this section share the following hypotheses, called the standing hypotheses in their
docstrings. The group `G` is smooth and connected, `D(M) → G` is a closed immersion (`hπ`), the
nontrivial adjoint weights are roots (`hroot`), `ψ` is positive on the simple roots (`hψ`), and the
simple reflections are induced by elements of the Weyl group of `D(M)` in `G` (`hW`). -/

section Orbit

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {hπ : Function.Surjective π}
  (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i))
  (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)
  (hW : ∀ i ∈ b.support, ∃ σ ∈ BialgHom.weylGroup π hπ,
    ∀ x : M, σ (.ofAdd x) = .ofAdd (P.reflection i x))
  (hlam : lam ∈ dominantChamber P.flip b.flip)

include hroot hψ hW hlam

/-- **The orbits of dominant cocharacters that satisfy the Finkelberg–Mirković bounds.** Under
the standing hypotheses of this section, let `lam` be a dominant coweight. The orbit of `t^lam` lies
in the bound of `μ` exactly when
`⟨w₀ ν, μ⟩ ≤ ⟨w₀ ν, lam⟩` and `⟨ν, lam⟩ ≤ ⟨ν, μ⟩` for all dominant weights `ν` that extend to a
character of the opposite Borel subgroup with nonzero induced representation `∇(ν)`. Here
`⟨w₀ ν, lam⟩` and `⟨ν, lam⟩` are the extreme values of `lam` on the weights of `∇(ν)`. -/
theorem positiveLoopOrbit_loopPoint_le_finkelbergMirkovicBound_iff :
    positiveLoopOrbit (loopPoint k (π.cocharacter (P.coweightCocharacter lam))) ≤
        finkelbergMirkovicBound b π ψ μ ↔
      ∀ ν ∈ dominantChamber P b,
        ∀ χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal),
          Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
            χ.val = MonoidAlgebra.single (.ofAdd ν) 1 → π.oppositeParabolicInduced ψ χ ≠ ⊥ →
          P.toLinearMap (longestElement P b • ν) μ ≤ P.toLinearMap (longestElement P b • ν) lam ∧
            P.toLinearMap ν lam ≤ P.toLinearMap ν μ := by
  simp_rw [finkelbergMirkovicBound_def, le_iInf_iff,
    positiveLoopOrbit_loopPoint_le_representationBound_iff, coweightCocharacter_eq_toLinearMap,
    LinearMap.pairing_coweightCocharacter, neg_neg]
  refine forall₄_congr fun ν _ χ hχ ↦ ⟨fun h hne ↦ ?_, fun h y hy ↦ ?_⟩
  · -- Both `ν` and `w₀ ν` are weights of the induced representation.
    have hw {y : M} (hy : y ∈ MulAction.orbit P.weylGroup ν) :=
      h y (BialgHom.weightSpace_oppositeParabolicInduced_ne_bot_of_mem_orbit hπ hW hχ hne hy)
    exact ⟨(hw (MulAction.mem_orbit _ _)).1, (hw (MulAction.mem_orbit_self _)).2⟩
  · have hne : π.oppositeParabolicInduced ψ χ ≠ ⊥ := fun h₀ ↦ hy <| by
      have : Subsingleton (π.oppositeParabolicInduced ψ χ) :=
        Submodule.subsingleton_iff_eq_bot.mpr (Subcomodule.toSubmodule_eq_bot.mpr h₀)
      exact Submodule.eq_bot_of_subsingleton
    exact ⟨(h hne).1.trans
      (BialgHom.toLinearMap_longestElement_smul_le_of_weightSpace_oppositeParabolicInduced_ne_bot
        hroot hψ hπ hW hχ hlam hy),
      (BialgHom.toLinearMap_le_of_weightSpace_oppositeParabolicInduced_ne_bot
        hroot hψ hχ hlam hy).trans (h hne).2⟩

/-- **The orbit of `t^lam` satisfies the bounds of `μ`**, under the standing hypotheses of this
section, if `lam` is dominant and `⟨ν, lam⟩ ≤ ⟨ν, μ⟩` for all dominant weights `ν`. -/
theorem positiveLoopOrbit_loopPoint_le_finkelbergMirkovicBound
    (h : ∀ ν ∈ dominantChamber P b, P.toLinearMap ν lam ≤ P.toLinearMap ν μ) :
    positiveLoopOrbit (loopPoint k (π.cocharacter (P.coweightCocharacter lam))) ≤
      finkelbergMirkovicBound b π ψ μ :=
  ((positiveLoopOrbit_loopPoint_le_finkelbergMirkovicBound_iff hroot hψ hW hlam).mpr
    fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩).trans (finkelbergMirkovicBound_mono π ψ h)

/-- **The orbit of `t^lam` satisfies the bounds of `μ`**, under the standing hypotheses of this
section, if `lam` is dominant and `μ - lam` is a sum of simple coroots. For `lam = μ` this
says that the open Schubert cell of a dominant coweight `μ` lies in the Finkelberg–Mirković bound of
`μ`. -/
theorem positiveLoopOrbit_loopPoint_le_finkelbergMirkovicBound_of_rootLE
    (h : P.flip.rootLE b.flip lam μ) :
    positiveLoopOrbit (loopPoint k (π.cocharacter (P.coweightCocharacter lam))) ≤
      finkelbergMirkovicBound b π ψ μ :=
  (positiveLoopOrbit_loopPoint_le_finkelbergMirkovicBound hroot hψ hW hlam fun _ _ ↦ le_rfl).trans
    (finkelbergMirkovicBound_mono_of_rootLE π ψ h)

/-- **The affine Schubert variety of `lam` lies in the Finkelberg–Mirković bound of `μ`**, under the
standing hypotheses of this section, if `lam` is dominant and `μ - lam` is a sum of simple coroots:
the closure of the orbit of `t^lam` satisfies the bounds of `μ`. In particular the affine Schubert
variety of a dominant coweight `μ` lies in the Finkelberg–Mirković bound of `μ`. -/
theorem positiveLoopOrbitClosure_loopPoint_le_finkelbergMirkovicBound_of_rootLE
    (h : P.flip.rootLE b.flip lam μ) :
    positiveLoopOrbitClosure (loopPoint k (π.cocharacter (P.coweightCocharacter lam))) ≤
      finkelbergMirkovicBound b π ψ μ :=
  (positiveLoopOrbitClosure_le_iff (isClosedSubfunctor_finkelbergMirkovicBound b π ψ μ)).mpr
    (positiveLoopOrbit_loopPoint_le_finkelbergMirkovicBound_of_rootLE hroot hψ hW hlam h)

end Orbit

end

end TauCeti.HopfAlgebra

/-! ### Groups with root groups -/

open TauCeti.HopfAlgebra

namespace TauCeti.SplitMaximalTorus.RootGroups

universe u v w

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {r : ℕ} {ι : Type v} [Finite ι] {Y : Type w}
  [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} [P.IsReduced] (D : T.RootGroups P) {b : P.Base}
  {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
  (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) {μ lam : Y}

include D hψ

/-- **The affine Schubert variety of `lam` lies in the Finkelberg–Mirković bound of `μ`**, for a
connected group of finite type over a field with a system of root groups, if the cocharacter `ψ`
defining the bound is positive on the simple roots, `lam` is dominant and `μ - lam` is a sum of
simple coroots. This is
`positiveLoopOrbitClosure_loopPoint_le_finkelbergMirkovicBound_of_rootLE`, whose hypotheses on `G`
follow from the root groups. -/
theorem positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound_of_rootLE
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hle : P.flip.rootLE b.flip lam μ) :
    positiveLoopOrbitClosure (loopPoint k (T.cocharacter P lam)) ≤
      finkelbergMirkovicBound b T.coordinateMap.hom ψ μ := by
  have := D.algebraSmooth
  rw [T.cocharacter_def, ← coweightCocharacter_eq_toLinearMap]
  exact positiveLoopOrbitClosure_loopPoint_le_finkelbergMirkovicBound_of_rootLE (P := P)
    (hπ := T.surjective)
    (fun _ hα ↦ (D.nontrivialAdjointWeights_subset_range_root hα).imp fun _ ↦ Eq.symm) hψ
    (fun i _ ↦ D.exists_mem_weylGroup_reflection i) hlam hle

/-- **The affine Schubert variety of a dominant coweight `μ` lies in the Finkelberg–Mirković bound
of `μ`**, for a connected group of finite type over a field with a system of root groups, if the
cocharacter `ψ` defining the bound is positive on the simple roots. -/
theorem positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound
    (hμ : μ ∈ dominantChamber P.flip b.flip) :
    positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) ≤
      finkelbergMirkovicBound b T.coordinateMap.hom ψ μ :=
  D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound_of_rootLE hψ hμ
    (P.flip.rootLE_refl b.flip μ)

omit [Finite ι] [P.IsReduced] hψ in
/-- The affine Schubert variety of a dominant coweight `μ` lies in the Finkelberg–Mirković bound of
`μ` for some cocharacter `ψ` which is positive on the simple roots, namely `2ρ^∨`. The root datum is
finite and reduced because it has root groups and a base; these two instances are needed to state
the bound. -/
theorem exists_positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound
    (hμ : μ ∈ dominantChamber P.flip b.flip) :
    ∃ (_ : Finite ι) (_ : P.IsReduced)
      (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      (∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) ∧
        positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) ≤
          finkelbergMirkovicBound b T.coordinateMap.hom ψ μ := by
  have := D.finite_index
  have := b.isReduced
  have hψ (i) (hi : i ∈ b.support) :=
    P.pairing_ofAdd_root_twoWeylCocharacter_pos b (support_subset_posRoots P b hi)
  exact ⟨‹_›, ‹_›, _, hψ,
    D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound hψ hμ⟩

end TauCeti.SplitMaximalTorus.RootGroups
