/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Functor
public import TauCeti.Algebra.Homology.DG.Twisted.Invertible
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.BarraudCornea

/-!
# The DG Floer complex

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a one-periodic Hamiltonian whose
contractible one-periodic orbits are nondegenerate, and `J` a one-periodic family of `ω`-tame almost
complex structures. Let `S` be a twisting chain system on the compactified moduli spaces of Floer
trajectories between the contractible one-periodic orbits, graded by `ind`. Evaluating its chains
into the Moore loops of a space `Y` at `y₀`, through a map `θ` from the free loop space to `Y`
sending the loops of all the orbits to `y₀`, gives the Barraud–Cornea cocycle
(`TauCeti.SmoothTwoForm.floerBarraudCorneaCocycle`) over the chain algebra `C^□_*(Ω_{y₀} Y; R)`. For
a DG local system `𝓕` on `(Y, y₀)`, a right DG module over that algebra, the **DG Floer complex** is
the twisted complex `𝓕 ⊗ ⟨P⟩` of this cocycle on the set `P` of orbits
(`TauCeti.SmoothTwoForm.dgFloerComplex`), with differential
`D(α ⊗ x) = dα ⊗ x + (-1)^{|α|} Σ_y α · m(x, y) ⊗ y`. When `S` represents the fundamental classes of
the moduli spaces, `ind` is the index of the orbits, and `θ` is the collapse of a tree through the
orbits followed by a homotopy inverse, this is the complex `FC_*(H, J, Ξ; 𝓕)` of Barraud, Damian,
Humilière and Oancea, read in the cohomological grading `C^n = C_{-n}`.

The complex is functorial in `𝓕` (`TauCeti.SmoothTwoForm.dgFloerComplexFunctor`), and a
quasi-isomorphism of DG local systems induces a quasi-isomorphism of DG Floer complexes.

## Homotopic chain systems

A homotopy `T` between two chain systems `S` and `S'` gives a continuation cocycle `1 + q_* h`
between their Barraud–Cornea cocycles
(`TauCeti.SmoothTwoForm.floerBarraudCorneaContinuationCocycle`). There is a broken trajectory from
`x` to `y` only when the action drops from `x` to `y`, so this matrix is unitriangular for the order
by action, hence invertible, and it induces an isomorphism of DG Floer complexes
(`TauCeti.SmoothTwoForm.dgFloerComplexIsoOfHomotopy`). No transversality is used, and nothing is
assumed about the grading `ind`: this differs from the Morse case
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfHomotopy`), where the order is by index and the
pseudo-gradient has to be Morse–Smale. The isomorphism depends on the homotopy. It is the identity
for the zero homotopy, the composite for a composite of homotopies, and natural in `𝓕`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `dgFloerComplex`: the DG Floer complex of a twisting chain system on the compactified moduli
  spaces, with coefficients in a DG local system.
* `dgFloerComplexFunctor`: the DG Floer complex as a functor of the DG local system.
* `Tames.autonomousDGFloerComplexFunctor`: this functor for an autonomous Hamiltonian and a fixed
  almost complex structure.
* `dgFloerComplexIsoOfHomotopy`: the continuation isomorphism of a homotopy of chain systems.
* `dgFloerComplexFunctorIsoOfHomotopy`: the same, as a natural isomorphism of functors.

## Main results

* `twistedCochainComplexXEquiv_dgFloerComplex_d`: the formula for the differential.
* `quasiIso_dgFloerComplexFunctor_map`: a quasi-isomorphism of DG local systems induces a
  quasi-isomorphism of DG Floer complexes.
* `dgFloerComplexIsoOfHomotopy_refl`, `dgFloerComplexIsoOfHomotopy_trans`: the continuation
  isomorphisms of the zero homotopy and of a composite of homotopies.
* `dgFloerComplexFunctorIsoOfHomotopy_refl`, `dgFloerComplexFunctorIsoOfHomotopy_trans`: the same
  for the natural isomorphisms.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.12, Propositions 3.9 and 3.13.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722.
-/

public section

noncomputable section

open CategoryTheory Function MulOpposite Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

universe uM

variable {E G : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ι : Type*} {c : ι → ℝ}
  (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
  (hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    ∀ i, c i ≠ contractibleLoopAction ω.val H x)
  (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
  (hdense : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
      closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    θ (orbitCircleLoop x) = y₀)
  [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
  {ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ}

/-! ### The DG Floer complex -/

section Complex

variable {R : Type*} [CommRing R]
  (S : TwistingChainSystem ind
    (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R)

/-- **The DG Floer complex** `𝓕 ⊗ ⟨P⟩` of a twisting chain system `S` on the compactified moduli
spaces of Floer trajectories between the set `P` of contractible one-periodic orbits, with
coefficients in a DG local system `𝓕` on `(Y, y₀)`: the twisted complex of the Barraud–Cornea
cocycle of `S`. Its body is exposed so that the continuation maps of twisted complexes are morphisms
of DG Floer complexes. -/
@[expose] def dgFloerComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).twistedCochainComplex 𝓕.differential 𝓕.isDGRightModule

/-- The DG Floer complex is the twisted complex of the Barraud–Cornea cocycle. -/
theorem dgFloerComplex_def (𝓕 : DGLocalSystem Y y₀ R) :
    dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 =
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        S).twistedCochainComplex 𝓕.differential 𝓕.isDGRightModule :=
  (rfl)

/-- **The differential of the DG Floer complex.** Read on families `a` of coefficients indexed by
the orbits, of total degree `n`, the coefficient of `D a` at the orbit `y` is
`d (a y) + Σ_x (-1)^{n + ind x} a x · m(x, y)`, where `m(x, y)` is the push-forward of the chain of
the moduli space from `x` to `y` along its evaluation into Moore loops, and `n + ind x` is the
degree of `a x`. -/
theorem twistedCochainComplexXEquiv_dgFloerComplex_d (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ)
    (a : (dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕).X n)
    (y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    (twistedCochainComplexXEquiv
        (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).mem_graded
        (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).twisting
        𝓕.isDGRightModule (n + 1)
        (((dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕).d n (n + 1)).hom
          a)).val y =
      𝓕.differential ((twistedCochainComplexXEquiv
        (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).mem_graded
        (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).twisting
        𝓕.isDGRightModule n a).val y) +
      ∑ x, (n + ind x).negOnePow • (op (cubicalChainSumMap R
          (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x y)
          (S.chain x y)) •
        (twistedCochainComplexXEquiv
          (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).mem_graded
          (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).twisting
          𝓕.isDGRightModule n a).val x) := by
  refine (congrFun (twistedCochainComplexXEquiv_d _ _ 𝓕.isDGRightModule n a) y).trans ?_
  rw [twistedDifferential_apply]
  refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [koszulTwist_one_eq_negOnePow_smul (R := R)
    (mem_twistedTotalGrading_iff.1 (Subtype.property _) x), smul_comm, floerBarraudCorneaCocycle_m]

/-! ### Functoriality in the coefficients -/

/-- **The DG Floer complex as a functor of the coefficients**: a DG local system `𝓕` on `(Y, y₀)`
goes to the DG Floer complex `𝓕 ⊗ ⟨P⟩` of the chain system `S`, and a morphism of DG local systems
acts on the coefficient of every orbit. -/
@[expose] def dgFloerComplexFunctor : DGLocalSystem.{uM} Y y₀ R ⥤ CochainComplex (ModuleCat R) ℤ :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ R)

/-- The DG Floer complex functor sends a DG local system to its DG Floer complex. -/
@[simp]
theorem dgFloerComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (dgFloerComplexFunctor hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).obj 𝓕 =
      dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the DG Floer complexes through the morphism of twisted
complexes of the Barraud–Cornea cocycle. -/
@[simp]
theorem dgFloerComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (φ : 𝓕 ⟶ 𝓖) :
    (dgFloerComplexFunctor hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).map φ =
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        S).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule φ :=
  (rfl)

/-- **DG Floer homology is invariant under quasi-isomorphisms of DG local systems**: a
quasi-isomorphism `𝓕 → 𝓖` induces a quasi-isomorphism of DG Floer complexes. -/
theorem quasiIso_dgFloerComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} {φ : 𝓕 ⟶ 𝓖}
    (hφ : DGRightModuleCat.IsQuasiIso φ) :
    QuasiIso
      ((dgFloerComplexFunctor hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).map φ) :=
  TwistingCocycle.quasiIso_twistedCochainComplexMap _ _ _ hφ

end Complex

section Continuation

variable [DecidableEq (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
  {R : Type*} [CommRing R]
  {S S' S'' : TwistingChainSystem ind
    (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R}

/-! ### The continuation isomorphism of a homotopy of chain systems -/

/-- **The continuation isomorphism of DG Floer complexes** induced by a homotopy `T` from the chain
system `S` to `S'`: the continuation map of `floerBarraudCorneaContinuationCocycle T`, with inverse
the continuation map of its inverse matrix. So homotopic chain systems give isomorphic DG Floer
complexes, by an isomorphism specified by the homotopy. -/
def dgFloerComplexIsoOfHomotopy (T : S.Homotopy S') (𝓕 : DGLocalSystem Y y₀ R) :
    dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 ≅
      dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S' 𝓕 :=
  (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    T).continuationIsoOfIsUnit
    (isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T) 𝓕.isDGRightModule

/-- The continuation isomorphism of a homotopy is the continuation map of its continuation
cocycle. -/
@[simp]
theorem dgFloerComplexIsoOfHomotopy_hom (T : S.Homotopy S') (𝓕 : DGLocalSystem Y y₀ R) :
    (dgFloerComplexIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T 𝓕).hom =
      (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        T).continuationHom 𝓕.isDGRightModule :=
  ContinuationCocycle.continuationIsoOfIsUnit_hom ..

/-- The inverse of the continuation isomorphism of a homotopy is the continuation map of the inverse
matrix of its continuation cocycle. -/
@[simp]
theorem dgFloerComplexIsoOfHomotopy_inv (T : S.Homotopy S') (𝓕 : DGLocalSystem Y y₀ R) :
    (dgFloerComplexIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T 𝓕).inv =
      ((floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        T).inverse (loopChain_isDGAlgebra Y y₀ R)
        ↑(isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
          hdense hθ T).unit⁻¹
        (isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense
          hθ T).mul_val_inv
        (isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense
          hθ T).val_inv_mul).continuationHom 𝓕.isDGRightModule :=
  ContinuationCocycle.continuationIsoOfIsUnit_inv ..

/-- The continuation isomorphism of the zero homotopy is the identity. -/
@[simp]
theorem dgFloerComplexIsoOfHomotopy_refl (𝓕 : DGLocalSystem Y y₀ R) :
    dgFloerComplexIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      (TwistingChainSystem.Homotopy.refl S) 𝓕 = Iso.refl _ := by
  simp only [dgFloerComplexIsoOfHomotopy, floerBarraudCorneaContinuationCocycle_refl]
  exact ContinuationCocycle.continuationIsoOfIsUnit_refl _ _

/-- **The continuation isomorphisms compose**: the continuation isomorphism of a composite of
homotopies of chain systems is the composite of their continuation isomorphisms. -/
@[simp]
theorem dgFloerComplexIsoOfHomotopy_trans (T : S.Homotopy S') (T' : S'.Homotopy S'')
    (𝓕 : DGLocalSystem Y y₀ R) :
    dgFloerComplexIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        (T.trans T'
          (floerBrokenTrajectorySpaceOrbitComp_assoc hω hωe hH hHper hJ hJper hJt hJ₀ hc)) 𝓕 =
      dgFloerComplexIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T 𝓕 ≪≫
        dgFloerComplexIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T' 𝓕 := by
  simp only [dgFloerComplexIsoOfHomotopy, floerBarraudCorneaContinuationCocycle_trans]
  exact ContinuationCocycle.continuationIsoOfIsUnit_comp ..

/-- **The continuation isomorphisms of a homotopy of chain systems are natural in the
coefficients**: the isomorphisms `TauCeti.SmoothTwoForm.dgFloerComplexIsoOfHomotopy` induced by a
homotopy `T` from `S` to `S'` form a natural isomorphism between the DG Floer complex functors of
`S` and `S'`, the natural isomorphism
`TauCeti.ContinuationCocycle.continuationNatIsoOfIsUnit` of the continuation cocycle of `T`. -/
def dgFloerComplexFunctorIsoOfHomotopy (T : S.Homotopy S') :
    dgFloerComplexFunctor.{uM} hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S ≅
      dgFloerComplexFunctor hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S' :=
  (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    T).continuationNatIsoOfIsUnit (loopChain_isDGAlgebra Y y₀ R)
    (isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T)

/-- At a DG local system `𝓕`, the natural continuation isomorphism of a homotopy is the
continuation isomorphism of DG Floer complexes with coefficients in `𝓕`. -/
@[simp]
theorem dgFloerComplexFunctorIsoOfHomotopy_hom_app (T : S.Homotopy S')
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (dgFloerComplexFunctorIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T).hom.app
        𝓕 =
      (dgFloerComplexIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T 𝓕).hom := by
  rw [dgFloerComplexFunctorIsoOfHomotopy, ContinuationCocycle.continuationNatIsoOfIsUnit_hom,
    ContinuationCocycle.continuationNatTrans_app, dgFloerComplexIsoOfHomotopy_hom]

/-- At a DG local system `𝓕`, the inverse of the natural continuation isomorphism of a homotopy is
the inverse of the continuation isomorphism of DG Floer complexes with coefficients in `𝓕`. -/
@[simp]
theorem dgFloerComplexFunctorIsoOfHomotopy_inv_app (T : S.Homotopy S')
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (dgFloerComplexFunctorIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T).inv.app
        𝓕 =
      (dgFloerComplexIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T 𝓕).inv := by
  rw [dgFloerComplexFunctorIsoOfHomotopy, ContinuationCocycle.continuationNatIsoOfIsUnit_inv,
    ContinuationCocycle.continuationNatTrans_app, dgFloerComplexIsoOfHomotopy_inv]

variable (S) in
/-- The natural continuation isomorphism of the zero homotopy is the identity. -/
@[simp]
theorem dgFloerComplexFunctorIsoOfHomotopy_refl :
    dgFloerComplexFunctorIsoOfHomotopy.{uM} hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      (TwistingChainSystem.Homotopy.refl S) = Iso.refl _ := by
  simp only [dgFloerComplexFunctorIsoOfHomotopy, floerBarraudCorneaContinuationCocycle_refl]
  exact ContinuationCocycle.continuationNatIsoOfIsUnit_refl _

/-- **The natural continuation isomorphisms compose**: the natural continuation isomorphism of a
composite of homotopies of chain systems is the composite of their natural continuation
isomorphisms. -/
@[simp]
theorem dgFloerComplexFunctorIsoOfHomotopy_trans (T : S.Homotopy S') (T' : S'.Homotopy S'') :
    dgFloerComplexFunctorIsoOfHomotopy.{uM} hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        (T.trans T'
          (floerBrokenTrajectorySpaceOrbitComp_assoc hω hωe hH hHper hJ hJper hJt hJ₀ hc)) =
      dgFloerComplexFunctorIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T ≪≫
        dgFloerComplexFunctorIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
          T' := by
  simp only [dgFloerComplexFunctorIsoOfHomotopy, floerBarraudCorneaContinuationCocycle_trans]
  exact ContinuationCocycle.continuationNatIsoOfIsUnit_comp ..

end Continuation

/-! ### The complex of an autonomous Hamiltonian -/

section Autonomous

variable {R : Type*} [CommRing R]

/-- **The DG Floer complex of an autonomous Hamiltonian** `H` and a fixed almost complex structure
`J₀` tamed by `ω`, as a functor of the coefficients: `TauCeti.SmoothTwoForm.dgFloerComplexFunctor`
for the constant families. -/
abbrev Tames.autonomousDGFloerComplexFunctor {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ω.Tames J₀) (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hc : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val (fun _ ↦ H) x)
    (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun _ ↦ ω.hamiltonianVectorField H) 0 1) (x 0))
    (hdense : ∀ x y : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      Ioo (contractibleLoopAction ω.val (fun _ ↦ H) y)
        (contractibleLoopAction ω.val (fun _ ↦ H) x) ⊆ closure (range c))
    (hθ : ∀ x : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      θ (orbitCircleLoop x) = y₀)
    [Fintype (contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1)]
    {ind : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1 → ℤ}
    (S : TwistingChainSystem ind (hJ.autonomousBrokenTrajectorySpaceComp hωe hH hc) R) :
    DGLocalSystem.{uM} Y y₀ R ⥤ CochainComplex (ModuleCat R) ℤ :=
  dgFloerComplexFunctor (H := fun _ ↦ H) (J := fun _ ↦ J₀.almostComplexStructureAt)
    hJ.isNondegenerate hωe (hH.comp contMDiff_snd)
    (fun _ ↦ rfl) (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_const J₀ α) (fun _ ↦ rfl)
    (fun _ ↦ (hJ.isNondegenerate.tames_iff).1 hJ)
    (fun _ ↦ ⟨J₀, J₀.almostComplexStructureAt_apply⟩) hc hnd hdense hθ S

end Autonomous

end TauCeti.SmoothTwoForm
