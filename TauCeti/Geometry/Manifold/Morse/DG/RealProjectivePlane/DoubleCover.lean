/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Morse.DG.LocalSystem
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Classical

/-!
# The fundamental class of the double cover of the real projective plane

Let `F` be the fibre over `y₀` of the double cover `S² → ℝℙ²`, the two unit vectors `e` and `t e` of
a line, and `C₀(F)` its free module over a commutative ring `R`, on which `π₁(ℝℙ², y₀)` acts by
permuting `e` and `t e`. The DG Morse homology of `ℝℙ²` of degree `-2` with coefficients in `C₀(F)`
is `R`, as is the homology `H₂(S²; R)` of the total space of the cover, to which it corresponds
through the grading `C^{-n} = C_n`. Write `[S²]` for a generator; no comparison with the singular
homology of `S²` is proved here. This file computes the component of `[S²]` at the maximum
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`), an element of `C₀(F) = R²`, which decides
whether `[S²]` lives over the fundamental class of the base in the sense of Barraud, Damian,
Humilière and Oancea.

The function on `ℝℙ²` is the moment function `[v] ↦ (∑ i, w i * v i ^ 2) / ∑ i, v i ^ 2` with three
distinct weights, and the cocycle is evaluated through a map `θ` homotopic to the identity.

* **Twisted by the orientation system.** The base `ℝℙ²` is not orientable, and its fundamental class
  has coefficients in its orientation local system `o`. For the opposite function, on the backward
  chain system twisted by `o`, and coefficients `C₀(F) ⊗ o`, the differential out of the maximum is
  `±(1 - t)`, whose kernel is spanned by `[e] + [t e]`. So the component of `[S²]` is `(1, 1)`.
* **Untwisted.** For the moment function itself with the signs of its trajectories and coefficients
  `C₀(F)`, the differential out of the maximum is `±(1 + t)`, whose kernel is spanned by
  `[e] - [t e]`. So the component of `[S²]` is `±(1, -1)`, the sign depending on the choice of `e`.

Over a nontrivial ring neither component is zero.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_linearEquiv_dgMorseMaxComponent_orientation_projectiveMomentFunction_real`: with
  coefficients in `C₀(F) ⊗ o`, the top homology is `R`, and the component at the maximum of the
  class of `r` is `r [e] + r [t e]`.
* `exists_linearEquiv_dgMorseMaxComponent_permutationLocalSystem_projectiveMomentFunction_real`:
  with coefficients in `C₀(F)`, the top homology is `R`, and the component at the maximum of the
  class of `r` is `r [e] - r [t e]`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3 and
  Proposition 2.5).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

open CategoryTheory Set HomologicalComplex Module MulOpposite
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

open RealProjectiveSpace

/-- The real projective plane. -/
local notation "ℝℙ²" => ℙ ℝ (Fin 3 → ℝ)

/-- The model with corners of the real projective plane. -/
local notation "𝓘₂" => 𝓘(ℝ, Fin 2 → ℝ)

/-- The permutation local system on the real projective plane of its double cover `S² → ℝℙ²`. -/
local notation "𝓟" => IsCoveringMap.permutationLocalSystem
  (isCoveringMap_sphereProjectivizationCover 2)

/-- The fibre of the permutation local system is the module of chains on the two unit vectors. -/
local notation "𝓣" => IsCoveringMap.permutationLocalSystemObjEquiv
  (isCoveringMap_sphereProjectivizationCover 2)

section Fibre

variable {R : Type} [CommRing R]

/-- Transport in the permutation local system moves the coefficient at `e` to the end point of the
lift from `e`. -/
private theorem permutationLocalSystemObjEquiv_transport_monodromy {x y : ℝℙ²}
    (γ : Path.Homotopic.Quotient x y) (e : sphereProjectivizationCover 2 ⁻¹' {x})
    (v : (𝓟 R).obj (FundamentalGroupoid.mk x)) :
    𝓣 R _ (LocalCoefficientSystem.transport (X := TopCat.of ℝℙ²) (𝓟 R) γ v)
        ((isCoveringMap_sphereProjectivizationCover 2).monodromy γ e) = 𝓣 R _ v e := by
  rw [LocalCoefficientSystem.transport_apply, IsCoveringMap.permutationLocalSystemObjEquiv_apply,
    IsCoveringMap.permutationLocalSystemObjEquiv_apply]
  exact Finsupp.mapDomain_apply_of_injective
    ((isCoveringMap_sphereProjectivizationCover 2).monodromy_bijective γ).injective _ _

/-- A loop acts on the two unit vectors of a line by the identity or the antipode, so as its
inverse does. -/
private theorem monodromyRepresentation_inv_permutationLocalSystem (y₀ : TopCat.of ℝℙ²)
    (g : FundamentalGroup (TopCat.of ℝℙ²) y₀) :
    LocalCoefficientSystem.monodromyRepresentation (𝓟 R) y₀ g⁻¹ =
      LocalCoefficientSystem.monodromyRepresentation (𝓟 R) y₀ g := by
  set P := (isCoveringMap_sphereProjectivizationCover 2).monodromyPerm y₀
  have hinv (e : sphereProjectivizationCover 2 ⁻¹' {(y₀ : ℝℙ²)}) : P g⁻¹ e = P g e := by
    have hneg : P g (fiberNeg e) = fiberNeg (P g e) := monodromy_fiberNeg _ e
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
    rcases eq_or_eq_fiberNeg e (P g e) with h | h
    · rw [h, h]
    · rw [h, hneg, h, fiberNeg_fiberNeg]
  refine LinearMap.ext fun v ↦ ?_
  -- The monodromy is defined by pushing chains forward along the action on the unit vectors.
  exact congrArg (fun p ↦ Finsupp.mapDomain (M := R) p v) (funext hinv)

/-- A submodule of the fibre of the permutation local system made of the chains whose coefficients
at the two unit vectors `e`, `t e` are `r` and `s r` is parametrised by `r`. -/
private theorem exists_linearEquiv_submodule_permutationLocalSystem {x : ℝℙ²}
    (e : sphereProjectivizationCover 2 ⁻¹' {x})
    (P : Submodule R ((𝓟 R).obj (FundamentalGroupoid.mk x))) (s : R)
    (h : ∀ a, a ∈ P ↔ 𝓣 R _ a (fiberNeg e) = s * 𝓣 R _ a e) :
    ∃ ψ : R ≃ₗ[R] P, ∀ r, (ψ r : (𝓟 R).obj (FundamentalGroupoid.mk x)) =
      (𝓣 R _).symm (Finsupp.single e r + Finsupp.single (fiberNeg e) (s * r)) := by
  set G : R →ₗ[R] (𝓟 R).obj (FundamentalGroupoid.mk x) := (𝓣 R _).symm.toLinearMap ∘ₗ
    (Finsupp.lsingle e + s • Finsupp.lsingle (fiberNeg e))
  have hG (r : R) :
      G r = (𝓣 R _).symm (Finsupp.single e r + Finsupp.single (fiberNeg e) (s * r)) := by
    simp [G]
  refine ⟨LinearEquiv.ofBijective (G.codRestrict P fun r ↦ (h _).2 ?_) ⟨?_, fun ⟨a, ha⟩ ↦
    ⟨𝓣 R _ a e, Subtype.ext ?_⟩⟩, fun r ↦ hG r⟩
  · rw [hG, LinearEquiv.apply_symm_apply]
    simp [fiberNeg_ne e, ne_fiberNeg e]
  · refine (injective_iff_map_eq_zero _).2 fun r hr ↦ ?_
    exact ((single_add_single_fiberNeg_eq_zero_iff e _ _).1 ((LinearEquiv.map_eq_zero_iff _).1
      ((hG r).symm.trans (congrArg Subtype.val hr)))).1
  · refine (hG _).trans ((LinearEquiv.symm_apply_eq _).2 ?_)
    rw [← (h a).1 ha, ← eq_single_add_single_fiberNeg]

end Fibre

variable {w : Fin 3 → ℝ} {X : (x : ℝℙ²) → TangentSpace 𝓘₂ x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hf : IsMorse 𝓘₂ (projectiveMomentFunction ℝ w))
  [Fintype (criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w))]
  {ι : Type*} {c : ι → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w),
    Ioo (projectiveMomentFunction ℝ w y) (projectiveMomentFunction ℝ w x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w)),
    c i ≠ projectiveMomentFunction ℝ w x)
  (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
  {θ : C(ℝℙ², TopCat.of ℝℙ²)} {y₀ : TopCat.of ℝℙ²}
  (hθ : ∀ x : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w), θ x = y₀)
  {R : Type} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w) ↦
    (manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) R)
  (hS : ∀ (x y : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w))
    (hxy : manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) x =
      manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) y + 1)
    (t : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) t =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        ((hX.isMorseSmale_projectiveMomentFunction_real
          (isMorse_projectiveMomentFunction_iff.1 hf)).morseBrokenTrajectorySpaceEquivSlice hf
            (hdense x y) hxy t))
  (H : θ.Homotopy (ContinuousMap.id ℝℙ²))
  (e : sphereProjectivizationCover 2 ⁻¹' {(y₀ : ℝℙ²)})

variable
  (hX₁ : ∀ b : Fin 3, manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 1 →
    ∀ x, mfderiv 𝓘₂ 𝓘₂ ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) =
      X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x))
  (hX₀₁ : (∀ b : Fin 3, manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 0 →
    ∀ x, mfderiv 𝓘₂ 𝓘₂ ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) =
      X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x)) ∨
    (∀ b : Fin 3, manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 1 →
    ∀ x, mfderiv 𝓘₂ 𝓘₂ ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) =
      X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x)))

include hS H in
/-- An entry of the cocycle kills an element of the fibre at `y₀` exactly when the Morse boundary
with local coefficients kills its transport along a path. -/
private theorem exists_classicalAction_barraudCorneaCocycle_m_eq_zero_iff
    (x : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w)) :
    ∃ γ : Path.Homotopic.Quotient (y₀ : ℝℙ²) (x : ℝℙ²),
      ∀ (y) (a : (𝓟 R).obj (FundamentalGroupoid.mk y₀)),
        classicalAction (𝓟 R) (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y)) a = 0 ↔
          hX.twistedMorseBoundaryMap 𝔬 (𝓟 R) x y
            (LocalCoefficientSystem.transport (X := TopCat.of ℝℙ²) (𝓟 R) γ a) = 0 :=
  ⟨_, fun y a ↦ (LinearEquiv.map_eq_zero_iff _).symm.trans (Eq.congr_left
    ((hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1
      hf)).transport_classicalAction_barraudCorneaCocycle_m hf hdense hθ hc S 𝔬 hS H _ x y a))⟩

include hS H hX₁ in
/-- Out of the maximum, the entries of the cocycle kill the multiples of `[e] - [t e]`. -/
private theorem forall_classicalAction_barraudCorneaCocycle_m_eq_zero_iff
    {xmax : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w)}
    (hmax : manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) xmax = 2)
    (a : (𝓟 R).obj (FundamentalGroupoid.mk y₀)) :
    (∀ y, classicalAction (𝓟 R)
        (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m xmax y)) a = 0) ↔
      𝓣 R _ a (fiberNeg e) = -𝓣 R _ a e := by
  obtain ⟨γ, hγ⟩ := exists_classicalAction_barraudCorneaCocycle_m_eq_zero_iff hX hf hdense hc 𝔬 hθ S
    hS H xmax
  have key (y : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w))
      (hy : manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) y = 1) :
      classicalAction (𝓟 R) (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m xmax y)) a = 0 ↔
        𝓣 R _ a (fiberNeg e) = -𝓣 R _ a e := by
    rw [hγ,
      twistedMorseBoundaryMap_eq_zero_iff_of_eq_two_projectiveMomentFunction_real hX hX₁ hf 𝔬 R hmax
        hy ((isCoveringMap_sphereProjectivizationCover 2).monodromy γ e), ← monodromy_fiberNeg]
    exact Eq.congr (permutationLocalSystemObjEquiv_transport_monodromy γ (fiberNeg e) a)
      (congrArg Neg.neg (permutationLocalSystemObjEquiv_transport_monodromy γ e a))
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨⟨y, hy⟩, -⟩ := exists_forall_eq_projectiveMomentFunction_real
      (isMorse_projectiveMomentFunction_iff.1 hf) (k := 1) (by norm_num)
    exact (key y hy).1 (h y)
  · by_cases hy : manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) y = 1
    · exact (key y hy).2 h
    · rw [hγ, twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one (by omega),
        LinearMap.zero_apply]

include hS H hX₀₁ in
/-- Into the minimum, the reversed entries of the cocycle kill the multiples of `[e] + [t e]`. -/
private theorem forall_classicalAction_unop_loopChainReversal_barraudCorneaCocycle_m_eq_zero_iff
    {xmin : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w)}
    (hmin : manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) xmin = 0)
    (a : (𝓟 R).obj (FundamentalGroupoid.mk y₀)) :
    (∀ y, classicalAction (𝓟 R) (op (GradedOpposite.unop
        (cubicalChainInternalGrading (MooreLoopSpace (TopCat.of ℝℙ²) y₀) R)
          (loopChainReversal (TopCat.of ℝℙ²) y₀ R
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).m y xmin)))) a = 0) ↔
      𝓣 R _ a (fiberNeg e) = 𝓣 R _ a e := by
  -- The two unit vectors of a line are permuted by involutions, so the reversal does not matter.
  simp only [classicalAction_unop_loopChainReversal (𝓟 R)
    (monodromyRepresentation_inv_permutationLocalSystem y₀)]
  have key (y : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w))
      (hy : manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) y = 1) :
      classicalAction (𝓟 R) (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m y xmin)) a = 0 ↔
        𝓣 R _ a (fiberNeg e) = 𝓣 R _ a e := by
    obtain ⟨γ, hγ⟩ := exists_classicalAction_barraudCorneaCocycle_m_eq_zero_iff hX hf hdense hc 𝔬 hθ
      S hS H y
    rw [hγ, twistedMorseBoundaryMap_eq_zero_iff_of_eq_one_projectiveMomentFunction_real hX hX₀₁ hf
      𝔬 R hy hmin ((isCoveringMap_sphereProjectivizationCover 2).monodromy γ e),
      ← monodromy_fiberNeg]
    exact Eq.congr (permutationLocalSystemObjEquiv_transport_monodromy γ (fiberNeg e) a)
      (permutationLocalSystemObjEquiv_transport_monodromy γ e a)
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨⟨y, hy⟩, -⟩ := exists_forall_eq_projectiveMomentFunction_real
      (isMorse_projectiveMomentFunction_iff.1 hf) (k := 1) (by norm_num)
    exact (key y hy).1 (h y)
  · by_cases hy : manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) y = 1
    · exact (key y hy).2 h
    · obtain ⟨γ, hγ⟩ := exists_classicalAction_barraudCorneaCocycle_m_eq_zero_iff hX hf hdense hc 𝔬
        hθ S hS H y
      rw [hγ, twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one (by omega),
        LinearMap.zero_apply]

include hS H hX₁ in
/-- **The fundamental class of `S²` over `ℝℙ²`, untwisted.** Let `X` commute with the reflection
negating the saddle coordinate, let the chain system `S` give each trajectory between consecutive
indices its sign, and let `θ` be homotopic to the identity. Take as coefficients the permutation
local system `C₀(F)` of the double cover `S² → ℝℙ²`, read at `y₀`, and let `e` be a point of the
fibre `F` over `y₀`. Then the DG Morse homology of degree `-2` is `R`, and the component at the
maximum of the class of `r` is `r [e] - r [t e]`, for `t` the antipode. So the fundamental class
`[S²]` has component `±(1, -1)`, which is not zero, although `ℝℙ²` has no fundamental class with
untwisted integral coefficients. -/
theorem exists_linearEquiv_dgMorseMaxComponent_permutationLocalSystem_projectiveMomentFunction_real
    {xmax : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w)}
    (hmax : manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) xmax =
      finrank ℝ (Fin 2 → ℝ)) :
    ∃ φ : R ≃ₗ[R] (hX.dgMorseComplex hf hdense hθ hc S
        (classicalDGLocalSystem y₀ (𝓟 R))).homology (-2), ∀ r,
      (hX.dgMorseMaxComponent hf hdense hθ hc S (classicalDGLocalSystem y₀ (𝓟 R)) hmax (-2) (φ r) :
          (classicalDGLocalSystem y₀ (𝓟 R)).isDGRightModule.Cohomology) =
        classicalDGLocalSystemCohomologyEquiv y₀ (𝓟 R)
          ((𝓣 R _).symm (Finsupp.single e r - Finsupp.single (fiberNeg e) r)) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  have huniq (x : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w))
      (hx : manifoldMorseIndex 𝓘₂ (projectiveMomentFunction ℝ w) x = finrank ℝ (Fin 2 → ℝ)) :
      x = xmax :=
    Subtype.ext (subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw _
      ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property, hx⟩
      ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 xmax.property, hmax⟩)
  obtain ⟨Φ, hΦ⟩ := hX.exists_linearEquiv_homology_dgMorseComplex_classical hf hdense hθ hc S (𝓟 R)
    hmax huniq (k := -2) (by simp)
  obtain ⟨ψ, hψ⟩ := exists_linearEquiv_submodule_permutationLocalSystem e
    (⨅ y, LinearMap.ker (classicalAction (𝓟 R)
      (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m xmax y)))) (-1) fun a ↦ by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, neg_one_mul]
    exact forall_classicalAction_barraudCorneaCocycle_m_eq_zero_iff hX hf hdense hc 𝔬 hθ S hS H e
      hX₁ (hmax.trans (finrank_fin_fun ℝ)) a
  refine ⟨ψ ≪≫ₗ Φ.symm, fun r ↦ ?_⟩
  rw [hΦ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hψ, neg_one_mul,
    Finsupp.single_neg, ← sub_eq_add_neg]

include hS H hX₀₁ in
/-- **The fundamental class of `S²` over `ℝℙ²`, twisted by the orientation system.** Let `X` commute
with the reflection at the minimum or at the saddle, let the chain system `S` give each trajectory
between consecutive indices its sign, and let `θ` be homotopic to the identity. For the opposite
function, on the backward chain system twisted by the orientation local system `o` of `ℝℙ²`, take
as coefficients `C₀(F) ⊗ o`, for `C₀(F)` the permutation local system of the double cover
`S² → ℝℙ²` read at `y₀`, and let `e` be a point of the fibre `F` over `y₀`. Then the DG Morse
homology of degree `-2` is `R`, and the component at the maximum of the class of `r` is
`r [e] + r [t e]`, for `t` the antipode. So the fundamental class `[S²]` has component `(1, 1)`. -/
theorem exists_linearEquiv_dgMorseMaxComponent_orientation_projectiveMomentFunction_real
    [Fintype (criticalPoints 𝓘₂ (-projectiveMomentFunction ℝ w))]
    {zmax : criticalPoints 𝓘₂ (-projectiveMomentFunction ℝ w)}
    (hzmax : manifoldMorseIndex 𝓘₂ (-projectiveMomentFunction ℝ w) zmax =
      finrank ℝ (Fin 2 → ℝ)) :
    letI o := RankOneLocalSystem.orientation R (finrank_fin_fun ℝ (n := 2)) y₀
    ∃ φ : R ≃ₗ[R] ((hX.neg hf).dgMorseComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-projectiveMomentFunction ℝ w) y) ((-projectiveMomentFunction ℝ w) x) ⊆
            closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseRankOneTwist hf hdense hθ hc o S)
        (o.tensor.obj (classicalDGLocalSystem y₀ (𝓟 R)))).homology (-2), ∀ r,
      DGRightModuleCat.restrictScalarsCohomologyEquiv o.twist (classicalDGLocalSystem y₀ (𝓟 R))
          ((hX.neg hf).dgMorseMaxComponent hf.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-projectiveMomentFunction ℝ w) y) ((-projectiveMomentFunction ℝ w) x) ⊆
                closure (range (-c))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc)
            (hX.negMorseRankOneTwist hf hdense hθ hc o S)
            (o.tensor.obj (classicalDGLocalSystem y₀ (𝓟 R))) hzmax (-2) (φ r)) =
        classicalDGLocalSystemCohomologyEquiv y₀ (𝓟 R)
          ((𝓣 R _).symm (Finsupp.single e r + Finsupp.single (fiberNeg e) r)) := by
  set o := RankOneLocalSystem.orientation R (finrank_fin_fun ℝ (n := 2)) y₀
  have hoo : o * o = 1 := RankOneLocalSystem.orientation_mul_self _ _
  have huniq (z : criticalPoints 𝓘₂ (-projectiveMomentFunction ℝ w))
      (hz : manifoldMorseIndex 𝓘₂ (-projectiveMomentFunction ℝ w) z = finrank ℝ (Fin 2 → ℝ)) :
      z = zmax :=
    eq_of_manifoldMorseIndex_neg_projectiveMomentFunction_real_eq_finrank
      (isMorse_projectiveMomentFunction_iff.1 hf) hz hzmax
  obtain ⟨Φ, hΦ⟩ := hX.exists_linearEquiv_homology_dgMorseComplex_negMorseRankOneTwist hf hdense hθ
    hc S (𝓟 R) hzmax huniq hoo (k := -2) (by simp)
  obtain ⟨ψ, hψ⟩ := exists_linearEquiv_submodule_permutationLocalSystem e
    (⨅ y : criticalPoints 𝓘₂ (projectiveMomentFunction ℝ w), LinearMap.ker (classicalAction (𝓟 R)
      (op (GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace (TopCat.of ℝℙ²) y₀) R)
        (loopChainReversal (TopCat.of ℝℙ²) y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m y
          (Set.equivOfEq criticalPoints_neg zmax))))))) 1 fun a ↦ by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, one_mul]
    exact forall_classicalAction_unop_loopChainReversal_barraudCorneaCocycle_m_eq_zero_iff hX hf
      hdense hc 𝔬 hθ S hS H e hX₀₁ (hf.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hzmax)
      a
  refine ⟨ψ ≪≫ₗ Φ.symm, fun r ↦ (hΦ _).trans ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hψ, one_mul]

end IsAdaptedPseudoGradient

end TauCeti
