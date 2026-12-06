/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.EilenbergMacLane
public import TauCeti.Topology.PathSpace.Moore.Replacement.Identity

/-!
# Checks of the DG direct map of the constant loops on spheres and tori

Let `Q` be a path-connected space with a point `x`, `𝓛₀Q` its contractible free loops,
`i_Q : Q → 𝓛₀Q` the constant loops and `⋆ = i_Q x`. For the DG local system `𝓕 = C_*(Ω𝓛₀Q)` of
the inclusion of `⋆` into `𝓛₀Q`, Barraud, Damian, Humilière and Oancea detect the higher homotopy
of `Q` in the kernel of the direct map `i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)` (their
Proposition 5.11). Here `i_{Q*}` is the direct map of DG local systems computed by Brown models
(`TauCeti.RowFiniteContinuationCocycle.directMap`): it needs Brown models `M` of `Q` at `x` and `N`
of `𝓛₀Q` at `⋆`, and a continuation cocycle `ν` lifting `i_Q` up to a homotopy `k`. This file
checks the general results of
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop` on spheres and tori, for
this DG direct map itself rather than for the map of path spaces that computes it (the checks of
`TauCeti.Examples.AlgebraicTopology.Homotopy.ConstantLoopKernel`).

* **The data exist.** Every path-connected `Q : Type` has Brown models at every point
  (`TauCeti.nonempty_brownModel`), and a continuation cocycle with its homotopy lifting `i_Q`
  between any two of them (`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`).
  So none of the statements below is vacuous.
* **Spheres of dimension at least three.** For the unit sphere `Sⁿ⁺³` of an `(n + 4)`-dimensional
  real normed space, `πⱼ(Sⁿ⁺³)` vanishes for `j < n + 3`, so the kernel of `i_{Q*}` in degree
  `-(n + 1)` is `πₙ₊₃(Sⁿ⁺³) ≅ ℤ`
  (`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv`,
  `TauCeti.homotopyGroupSphereAddEquivOfFinrankEq`). For `S³` this is the kernel in degree `-1`,
  the group `H₁(Ω²S³) = π₃(S³) = ℤ`. Since `ℤ` has no `2`-torsion, the homotopy groups of `S³`
  detect the degree `2`, and some class of the kernel is not killed by `2`: this is the third
  case of Proposition 5.11 for `d = 2`
  (`TauCeti.BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop`).
* **The two-sphere.** `π₂(S²) ≅ ℤ` is nontrivial, so the kernel of `i_{S²*}` in degree `0`
  contains a copy of `ℤ` (the case `k = 2` of Proposition 5.11,
  `TauCeti.BrownModel.exists_injective_homologyMap_directMap_constContractibleLoop_zero`), and
  `i_{S²*}` is not injective in degree `0`.
* **Tori.** A torus `T^r = Fin r → Circle` is aspherical (`Circle.isAspherical_pi`), so `i_{T^r*}`
  is a quasi-isomorphism for every DG local system on `𝓛₀T^r`
  (`TauCeti.BrownModel.quasiIso_directMap_constContractibleLoop`), and in particular injective in
  every degree with coefficients in `𝓕`: on a torus no class of the kernel feeds the cotangent
  criterion.
* **The choice of coefficients matters.** With coefficients in the DG local system `C_*(F')` of
  the identity of `𝓛₀Q`, whose fibre `F'` is the contractible space of Moore paths ending at `⋆`,
  the direct map `i_{Q*}` is injective in every degree for every path-connected `Q`, so on `S²`
  and `S³` as well. Brown's theorem reads it as the map of total spaces
  `Q ×_{𝓛₀Q} E' → 𝓛₀Q`, `(y, (e, γ)) ↦ e`, from the base change along `i_Q` of the Moore-path
  replacement `E'` of the identity
  (`TauCeti.BrownModel.homologyMap_directMap_fibrationHomologyIso_hom`), and this map is injective
  on homology
  (`TauCeti.Examples.ConstantLoopDirectMap.injective_homologyMap_proj_comp_pullbackSnd`): moving
  `e` along `γ` is a homotopy to `i_Q ∘ fst`
  (`TauCeti.MooreReplacement.homotopic_comp_proj_endpoint`), evaluation at the base point is a
  left inverse of `i_Q`, and `fst : Q ×_{𝓛₀Q} E' → Q` is a homotopy equivalence
  (`TauCeti.MooreReplacement.pullbackIdHomotopyEquiv`). A form of Proposition 5.11 for unspecified
  coefficients would therefore be false.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Propositions 5.9 and 5.11.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Metric Module
open scoped Topology Topology.Homotopy

namespace TauCeti

/-! ### The data exist -/

/-- **The data of the direct map of the constant loops exist.** For a path-connected space `Q` and
a point `x`, there are Brown models `M` of `Q` at `x` and `N` of `𝓛₀Q` at the constant loop `⋆`,
a continuation cocycle `ν` from the image of the cocycle of `M` under the constant loops to the
cocycle of `N`, and a homotopy `k` along which `ν` lifts the comparison of `M`. These are the data
of the direct map `i_{Q*}` in the statements below. -/
example {Q : Type} [TopologicalSpace Q] [PathConnectedSpace Q] (x : Q) (R : Type) [CommRing R] :
    ∃ (P S : Type) (ind : P → ℤ) (indS : S → ℤ) (M : BrownModel Q x Unit R P ind)
      (N : BrownModel (contractibleLoops Q) (constContractibleLoop x) Unit R S indS)
      (ν : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R constContractibleLoop rfl)) N.cocycle)
      (k : P → cubicalChainModule
        (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) Unit R),
      (∀ y, k y ∈ cubicalChainModuleGrading
        (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) Unit R (-ind y - 1)) ∧
      ∀ y, cubicalChainModuleDifferential
          (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) Unit R (k y) +
          rowFiniteSignedMap (R := R)
            (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R)
            (𝒜 := cubicalChainGrading
              (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) R) k
            ((M.cocycle.map (loopChainMap R constContractibleLoop rfl)).m y) =
        cubicalChainModuleLinearMap R (MoorePathFrom.map constContractibleLoop rfl)
            (M.comparison y) -
          Finsupp.linearCombination
            (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R) N.comparison
            (ν.ν y) := by
  obtain ⟨P, ind, ⟨M⟩⟩ := nonempty_brownModel Unit R x
  obtain ⟨S, indS, ⟨N⟩⟩ := nonempty_brownModel Unit R (constContractibleLoop x)
  obtain ⟨ν, k, hk_mem, hk⟩ :=
    BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy M N constContractibleLoop rfl
  exact ⟨P, S, ind, indS, M, N, ν, k, hk_mem, hk⟩

/-! ### Spheres -/

section Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : sphere (0 : E) 1)
  {H : Type*} {P S : Type} {ind : P → ℤ} {indS : S → ℤ}
  {M : BrownModel (sphere (0 : E) 1) x H ℤ P ind}
  {N : BrownModel (contractibleLoops (sphere (0 : E) 1)) (constContractibleLoop x) H ℤ S indS}
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule
    (MoorePathFrom (contractibleLoops (sphere (0 : E) 1)) (constContractibleLoop x)) H ℤ}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops (sphere (0 : E) 1)) (constContractibleLoop x)) H ℤ
      (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops (sphere (0 : E) 1)) (constContractibleLoop x)) H ℤ (k y) +
      rowFiniteSignedMap (R := ℤ)
        (A := loopChainAlgebra (contractibleLoops (sphere (0 : E) 1)) (constContractibleLoop x) ℤ)
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops (sphere (0 : E) 1)) (constContractibleLoop x)) ℤ) k
        ((M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops (sphere (0 : E) 1)) (constContractibleLoop x) ℤ)
        N.comparison (ν.ν y))

include hk_mem hk

/-- **On `Sⁿ⁺³` the kernel of `i_{Q*}` in degree `-(n + 1)` is `ℤ`.** For the unit sphere `Sⁿ⁺³`
of an `(n + 4)`-dimensional real normed space, the kernel of the direct map of the constant loops
with coefficients in `𝓕 = C_*(Ω𝓛₀Sⁿ⁺³)`, in degree `-(n + 1)`, is isomorphic to
`πₙ₊₃(Sⁿ⁺³) ≅ ℤ`, since `πⱼ(Sⁿ⁺³)` vanishes for `j < n + 3`. For `n = 0` this is
`H₁(Ω²S³) = π₃(S³) = ℤ` in degree `-1`. -/
example {n : ℕ} (hE : finrank ℝ E = n + 4) :
    Nonempty (ℤ ≃+ ↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ))) : ModuleCat.{0} ℤ)) := by
  have := Module.finite_of_finrank_eq_succ hE
  have : PathConnectedSpace (sphere (0 : E) 1) := isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by rw [← finrank_eq_rank, hE]; norm_cast; omega) 0 zero_le_one
  exact ⟨(homotopyGroupSphereAddEquivOfFinrankEq (n := n + 1) (by omega) x).symm.trans
    (BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv ν hk_mem hk n
      fun j hj ↦ subsingleton_homotopyGroup_sphere_of_lt (n := n + 3) hE
        (by simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) x)⟩

/-- **On `S³` the kernel of `i_{Q*}` is not `2`-torsion**: some class of `H(S³; i_Q^* 𝓕)` killed
by the direct map of the constant loops is not killed by `2`. The homotopy groups of `S³` detect
the degree `2`, since no power `2 ^ m` kills the generator of `π₃(S³) ≅ ℤ`. -/
example (hE : finrank ℝ E = 4) :
    ∃ n : ℕ, ∃ z, (homologyMap (ν.directMap (fibrationLocalSystem ℤ
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)).hom
      z = 0 ∧ (2 : ℤ) • z ≠ 0 := by
  have := Module.finite_of_finrank_eq_succ hE
  have : PathConnectedSpace (sphere (0 : E) 1) := isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by rw [← finrank_eq_rank, hE]; norm_cast) 0 zero_le_one
  let e := homotopyGroupSphereAddEquivOfFinrankEq (n := 1) hE x
  have hd : HomotopyGroupsDetectDegree (sphere (0 : E) 1) x 2 :=
    .of_forall_exists_zpow_pow_ne_one (ℓ := 0) fun m _ ↦ ⟨Additive.toMul (e.symm 1), fun h ↦ by
      have h' := congrArg (fun a ↦ e (Additive.ofMul a)) h
      simp at h'⟩
  exact BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop _ _ hd M N ν
    hk_mem hk

/-- **On `S²` the kernel of `i_{Q*}` contains `ℤ` in degree `0`**: since `π₂(S²) ≅ ℤ` is
nontrivial, there is an injective additive map from `ℤ` into `H⁰(S²; i_Q^* 𝓕)` whose image the
direct map of the constant loops kills. -/
example (hE : finrank ℝ E = 3) :
    ∃ f : ℤ →+ _, Function.Injective f ∧ ∀ r, (homologyMap (ν.directMap (fibrationLocalSystem ℤ
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0).hom
          (f r) = 0 := by
  have := Module.finite_of_finrank_eq_succ hE
  have : PathConnectedSpace (sphere (0 : E) 1) := isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by rw [← finrank_eq_rank, hE]; norm_cast) 0 zero_le_one
  have := nontrivial_homotopyGroup_sphere (n := 0) hE x
  obtain ⟨f, hf, hf0⟩ :=
    BrownModel.exists_injective_homologyMap_directMap_constContractibleLoop_zero _ x M N ν
      hk_mem hk
  exact ⟨f.toAddMonoidHom, hf, hf0⟩

/-- **On `S²` the direct map of the constant loops is not injective in degree `0`**, with
coefficients in `𝓕 = C_*(Ω𝓛₀S²)`. -/
example (hE : finrank ℝ E = 3) :
    ¬Function.Injective (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0).hom := by
  intro h
  have := Module.finite_of_finrank_eq_succ hE
  have : PathConnectedSpace (sphere (0 : E) 1) := isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by rw [← finrank_eq_rank, hE]; norm_cast) 0 zero_le_one
  have := nontrivial_homotopyGroup_sphere (n := 0) hE x
  obtain ⟨f, hf, hf0⟩ :=
    BrownModel.exists_injective_homologyMap_directMap_constContractibleLoop_zero _ x M N ν
      hk_mem hk
  exact one_ne_zero (hf ((h ((hf0 1).trans (map_zero _).symm)).trans (map_zero f).symm))

end Sphere

/-! ### Tori -/

section Torus

variable {r : ℕ} {H : Type*} {R : Type} [CommRing R] {P S : Type} {ind : P → ℤ} {indS : S → ℤ}
  {M : BrownModel (Fin r → Circle) 1 H R P ind}
  {N : BrownModel (contractibleLoops (Fin r → Circle)) (constContractibleLoop 1) H R S indS}
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap R constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule
    (MoorePathFrom (contractibleLoops (Fin r → Circle)) (constContractibleLoop 1)) H R}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops (Fin r → Circle)) (constContractibleLoop 1)) H R
      (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops (Fin r → Circle)) (constContractibleLoop 1)) H R (k y) +
      rowFiniteSignedMap (R := R)
        (A := loopChainAlgebra (contractibleLoops (Fin r → Circle)) (constContractibleLoop 1) R)
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops (Fin r → Circle)) (constContractibleLoop 1)) R) k
        ((M.cocycle.map (loopChainMap R constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap R (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops (Fin r → Circle)) (constContractibleLoop 1) R)
        N.comparison (ν.ν y))

include hk_mem hk

/-- **On a torus the direct map of the constant loops is a quasi-isomorphism** for every DG local
system `𝓖` on `𝓛₀T^r`, since `T^r` is aspherical. -/
example (𝓖 : DGLocalSystem (contractibleLoops (Fin r → Circle)) (constContractibleLoop 1) R) :
    QuasiIso (ν.directMap 𝓖) :=
  BrownModel.quasiIso_directMap_constContractibleLoop _ _ M N (Circle.isAspherical_pi 1) ν
    hk_mem hk 𝓖

/-- **On a torus the kernel of `i_{Q*}` vanishes**: with coefficients in `𝓕 = C_*(Ω𝓛₀T^r)`, the
direct map of the constant loops is injective in every degree. -/
example (n : ℤ) :
    Function.Injective (homologyMap (ν.directMap (fibrationLocalSystem R
      (ContinuousMap.const Unit (constContractibleLoop 1)) (constContractibleLoop 1))) n).hom := by
  have := BrownModel.quasiIso_directMap_constContractibleLoop _ _ M N (Circle.isAspherical_pi 1) ν
    hk_mem hk (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop 1))
      (constContractibleLoop 1))
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

end Torus

/-! ### The choice of coefficients matters -/

section Identity

open MooreReplacement

variable {Q : Type} [TopologicalSpace Q]

namespace Examples.ConstantLoopDirectMap

/-- On the base change `Q ×_{𝓛₀Q} E'` along the constant loops of the Moore-path replacement `E'`
of the identity of `𝓛₀Q`, the map `(y, (e, γ)) ↦ e` to `𝓛₀Q` is injective on cubical homology.
It is homotopic to `i_Q ∘ fst`, evaluation at the base point is a left inverse of `i_Q`, and the
projection `fst` to `Q` is a homotopy equivalence. -/
theorem injective_homologyMap_proj_comp_pullbackSnd (R : Type) [CommRing R] (n : ℕ) :
    Function.Injective (homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
      ((proj (ContinuousMap.id (contractibleLoops Q))).comp
        (TopCat.pullbackSnd (TopCat.ofHom (constContractibleLoop (Q := Q)))
          (TopCat.ofHom (endpoint (ContinuousMap.id (contractibleLoops Q))))).hom))) n).hom := by
  set q := ContinuousMap.id (contractibleLoops Q)
  set iQ := TopCat.ofHom (constContractibleLoop (Q := Q))
  set fst := TopCat.pullbackFst iQ (TopCat.ofHom (endpoint q))
  set snd := TopCat.pullbackSnd iQ (TopCat.ofHom (endpoint q))
  -- the homology map of a continuous map, and its functoriality and homotopy invariance
  let hm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :=
    homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) n
  have hm_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(X, Y)) (g : C(Y, Z)) : hm (g.comp f) = hm f ≫ hm g := by
    simp only [hm, TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, homologyMap_comp]
  have hm_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
      (h : f.Homotopic g) : hm f = hm g :=
    TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex (f := TopCat.ofHom f)
      (g := TopCat.ofHom g) h.some n
  -- `(y, (e, γ)) ↦ e` is homotopic to `(y, (e, γ)) ↦ γ(ℓ) = i_Q y`, so evaluation at the base
  -- point after it is homotopic to `fst`.
  have h₁ : ((proj q).comp snd.hom).Homotopic (constContractibleLoop.comp fst.hom) := by
    have h := ContinuousMap.Homotopic.comp (homotopic_comp_proj_endpoint q)
      (ContinuousMap.Homotopic.refl snd.hom)
    have hsq : (endpoint q).comp snd.hom = constContractibleLoop.comp fst.hom :=
      TopCat.comp_pullbackSnd_eq_comp_pullbackFst iQ (TopCat.ofHom (endpoint q))
    rwa [ContinuousMap.id_comp, hsq] at h
  have h₂ : hm ((proj q).comp snd.hom) ≫ hm basepointContractibleLoop = hm fst.hom := by
    rw [← hm_comp, hm_homotopic
        (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h₁),
      ← ContinuousMap.comp_assoc, basepointContractibleLoop_comp_constContractibleLoop,
      ContinuousMap.id_comp]
  -- `fst` is a homotopy equivalence, hence an isomorphism on homology.
  have hfst : fst.hom = (pullbackIdHomotopyEquiv (constContractibleLoop (Q := Q))).toFun :=
    ContinuousMap.ext fun z ↦ (pullbackIdHomotopyEquiv_apply _ z).symm
  have := ContinuousMap.HomotopyEquiv.quasiIso_normalizedCubicalChainComplex_map (k := R)
    (pullbackIdHomotopyEquiv (constContractibleLoop (Q := Q)))
  have : IsIso (hm fst.hom) := by
    simp only [hm, hfst]
    infer_instance
  have : Mono (hm ((proj q).comp snd.hom) ≫ hm basepointContractibleLoop) := by
    rw [h₂]
    infer_instance
  exact (ModuleCat.mono_iff_injective _).1 (mono_of_mono _ (hm basepointContractibleLoop))

end Examples.ConstantLoopDirectMap

variable [PathConnectedSpace Q] (x : Q) {H : Type*} {R : Type} [CommRing R] {P S : Type}
  {ind : P → ℤ} {indS : S → ℤ} {M : BrownModel Q x H R P ind}
  {N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H R S indS}
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap R constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (k y) +
      rowFiniteSignedMap (R := R)
        (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R)
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) R) k
        ((M.cocycle.map (loopChainMap R constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap R (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R) N.comparison (ν.ν y))

include hk_mem hk

/-- **With the coefficients of the identity of `𝓛₀Q`, `i_{Q*}` is injective for every `Q`.** The
DG local system `C_*(F')` of the identity of `𝓛₀Q` has a contractible fibre `F'`, the Moore paths
ending at `⋆`, and Brown's theorem identifies the homology with these coefficients with the
homology of the total spaces. The direct map of the constant loops is then injective in every
degree, whatever the higher homotopy of `Q`; in particular on `S²` and `S³`, where with the
coefficients `𝓕 = C_*(Ω𝓛₀Q)` its kernel is nonzero. -/
example (n : ℕ) :
    Function.Injective (homologyMap (ν.directMap (fibrationLocalSystem R
      (ContinuousMap.id (contractibleLoops Q)) (constContractibleLoop x))) (-n)).hom := by
  have h := BrownModel.homologyMap_directMap_fibrationHomologyIso_hom M N ν hk_mem hk
    (ContinuousMap.id (contractibleLoops Q)) n
  have : Mono (homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
      ((proj (ContinuousMap.id (contractibleLoops Q))).comp
        (TopCat.pullbackSnd (TopCat.ofHom (constContractibleLoop (Q := Q)))
          (TopCat.ofHom (endpoint (ContinuousMap.id (contractibleLoops Q))))).hom))) n) :=
    (ModuleCat.mono_iff_injective _).2
      (Examples.ConstantLoopDirectMap.injective_homologyMap_proj_comp_pullbackSnd R n)
  have : Mono (homologyMap (ν.directMap (fibrationLocalSystem R
      (ContinuousMap.id (contractibleLoops Q)) (constContractibleLoop x))) (-n) ≫
        (N.fibrationHomologyIso (ContinuousMap.id (contractibleLoops Q)) n).hom) := by
    rw [h]
    infer_instance
  exact (ModuleCat.mono_iff_injective _).1 (mono_of_mono _ (N.fibrationHomologyIso _ n).hom)

end Identity

end TauCeti
