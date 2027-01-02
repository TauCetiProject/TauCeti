/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem.ConstantLoop
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit.Fibration

/-!
# The constant loops in free-loop DG Morse homology along counts of continuation trajectories

Let `M` be a closed connected Riemannian manifold, `x₀` a point of `M`, `⋆` the constant loop at
`x₀`, and `𝓕 = C_*(Ω𝓛M)` the DG local system at `⋆` of the inclusion of `⋆` into the free loop space
`𝓛M`. A DG Morse system `S` for the component `𝓛₀M` of `⋆`
(`TauCeti.Manifold.FreeLoopDGMorseSystem`) computes the DG Morse homology `H_*(𝓛₀M; 𝓕)` as the
direct limit of the DG Morse homologies of the finite approximations `W₀ → W₁ → ⋯` by closed broken
geodesics, along maps which count continuation trajectories. Such a system exists
(`TauCeti.Manifold.FreeLoopDGMorseSystem.nonempty`). The coefficients are in a ring whose only unit
is `1`, such as `ZMod 2`.

The approximation `W₀` is `M`, mapped to `𝓛₀M` by the constant loops `i`, and the map from it to the
direct limit is

`i_* : H_*(M; i^* 𝓕) → H_*(𝓛₀M; 𝓕)`.

Over every commutative ring this map and its kernel, the reduced homology of the double loop space
`Ω²M`, are computed in
`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem.ConstantLoop` for the
direct maps characterized by a lifting property. This file deduces the same statements for `S` from
those for its cell system `S.toCellSystem`, which has the same DG Morse homology
(`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctorIsoCellSystem`). The isomorphism
`H_m(M; i^* 𝓕) ≅ H_m(Ω²M)` involves only the DG Morse datum of `W₀` and is
`TauCeti.Manifold.FreeLoopDGMorseCellSystem.stageZeroHomologyIso` for `S.toCellSystem`.

## Main definitions

In the namespace `TauCeti.Manifold.FreeLoopDGMorseSystem`:

* `kernelToHomologyIsoCellSystem`: the map from a finite approximation to the DG Morse homology of
  the free loop space has the same kernel for `S` and for its cell system.
* `kernelToHomologyZeroIso`: `ker i_* ≅ H~_m(Ω²M)`.
* `kernelToHomologyZeroDegreeZeroLinearEquiv`: in degree zero,
  `ker i_* ≃ₗ[k] ({a : π₂(M, x₀) // a ≠ 1} →₀ k)`.

## Main results

In the namespace `TauCeti.Manifold.FreeLoopDGMorseSystem`:

* `toHomology_zero_app_comp_fibrationHomologyMap`: `i_*` is the map induced by `Ω²M → pt`.
* `isZero_homologyFunctor_succ_obj_fibrationLocalSystem_const`: `H_*(𝓛₀M; 𝓕)` vanishes in positive
  degrees.
* `toHomology_app_apply_eq_zero_iff`: a class on a finite approximation vanishes in the direct limit
  for `S` if and only if it does for its cell system.
* `exists_ne_zero_toHomology_zero_app_eq_zero_zmod_two`: over `ℤ/2`, the kernel of `i_*` is nonzero
  if `π₂(M)` is nontrivial or squaring is not onto some `π_{ℓ+3}(M)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and its proof.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Theorem 7.2.1 and
  Propositions 13.2.3 and 13.2.5.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory CategoryTheory.Limits HomologicalComplex Metric Set
open scoped ContDiff Manifold Topology Topology.Homotopy

namespace TauCeti.Manifold

namespace FreeLoopDGMorseSystem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}
  {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {k : Type} [CommRing k] [Subsingleton kˣ]

/-! ### The coefficients in the chains on the based loops of the free loop space -/

section Point

variable {γ₀ : MooreFreeLoopSpace M} (S : FreeLoopDGMorseSystem hr k γ₀) (m : ℕ)

/-- **The DG Morse homology of the free loop space with coefficients in the chains on its based
loops vanishes in positive degrees**: it is the homology of a point. -/
theorem isZero_homologyFunctor_succ_obj_fibrationLocalSystem_const :
    IsZero ((S.homologyFunctor (m + 1 : ℕ)).obj (fibrationLocalSystem k (.const Unit γ₀) γ₀)) :=
  (S.toCellSystem.isZero_homologyFunctor_succ_obj_fibrationLocalSystem_const m).of_iso
    ((S.homologyFunctorIsoCellSystem _).app _)

end Point

/-! ### The kernel of the map from a finite approximation -/

section Kernel

universe uM

variable {γ₀ : MooreFreeLoopSpace M} (S : FreeLoopDGMorseSystem hr k γ₀) (n : ℕ) (p : ℤ)
  (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k)

open scoped Classical in
/-- **The kernel of the map from a finite approximation** to the DG Morse homology of the free loop
space is the same for a DG Morse system and for its cell system, for every DG local system. -/
def kernelToHomologyIsoCellSystem :
    kernel ((S.toHomology n p).app 𝓕) ≅ kernel ((S.toCellSystem.toHomology n p).app 𝓕) :=
  kernel.mapIso _ _ (Iso.refl _) ((S.homologyFunctorIsoCellSystem p).app 𝓕) <| by
    rw [Iso.app_hom, ← NatTrans.comp_app, toHomology_comp_homologyFunctorIsoCellSystem_hom,
      Iso.refl_hom, Category.id_comp]

open scoped Classical in
/-- The identification `kernelToHomologyIsoCellSystem` is that of two submodules of the homology of
the finite approximation. -/
@[reassoc (attr := simp)]
theorem kernelToHomologyIsoCellSystem_hom_ι :
    (S.kernelToHomologyIsoCellSystem n p 𝓕).hom ≫ kernel.ι _ = kernel.ι _ :=
  (kernel.lift_ι _ _ _).trans (Category.comp_id _)

variable {n p 𝓕} in
open scoped Classical in
/-- A class on a finite approximation vanishes in the DG Morse homology of the free loop space for a
DG Morse system if and only if it does for its cell system. -/
theorem toHomology_app_apply_eq_zero_iff
    {z : ((S.datum n).complexFunctor.obj 𝓕).homology (-p)} :
    (S.toHomology n p).app 𝓕 z = 0 ↔ (S.toCellSystem.toHomology n p).app 𝓕 z = 0 := by
  rw [← toHomology_comp_homologyFunctorIsoCellSystem_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  exact (map_eq_zero_iff _
    ((S.homologyFunctorIsoCellSystem p).app 𝓕).toLinearEquiv.injective).symm

end Kernel

/-! ### The direct map of the constant loops -/

variable [PathConnectedSpace M] {x₀ : M} (S : FreeLoopDGMorseSystem hr k (.const x₀)) (m : ℕ)

open scoped Classical in
/-- **The direct map of the constant loops is the map from the double loop space to a point.** Under
the isomorphism `H_m(M; i^* 𝓕) ≅ H_m(Ω²M)` of the cell system and the fibration comparison
`H_m(𝓛₀M; 𝓕) → H_m(pt)`, an isomorphism by `isIso_fibrationHomologyMap`, the map `i_*` from the
finite approximation with one vertex to the DG Morse homology of the free loop space is the map
induced by `Ω²M → pt`. -/
@[reassoc]
theorem toHomology_zero_app_comp_fibrationHomologyMap :
    (S.toHomology 0 m).app
          (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)) ≫
        S.fibrationHomologyMap (.const Unit (MooreFreeLoopSpace.const x₀)) m =
      (S.toCellSystem.stageZeroHomologyIso m).hom ≫
        homologyMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom (.const (Ω (Ω M x₀) (Path.refl x₀)) ()))) m := by
  rw [← S.toCellSystem.toHomology_zero_app_comp_fibrationHomologyMap m,
    ← homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap, ← Category.assoc,
    ← NatTrans.comp_app, toHomology_comp_homologyFunctorIsoCellSystem_hom]

open scoped Classical in
/-- **The kernel of the direct map of the constant loops is the reduced homology of the double loop
space** (Barraud–Damian–Humilière–Oancea, in the proof of their Proposition 5.11): the kernel of
`i_* : H_m(M; i^* 𝓕) → H_m(𝓛₀M; 𝓕)`, the map from the finite approximation with one vertex to the DG
Morse homology of the free loop space, is `H~_m(Ω²M; k)`. -/
def kernelToHomologyZeroIso :
    kernel ((S.toHomology 0 m).app
        (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀))) ≅
      (reducedSingularHomologyFunctor (ModuleCat.of k k) m).obj
        (TopCat.of (Ω (Ω M x₀) (Path.refl x₀))) :=
  S.kernelToHomologyIsoCellSystem 0 m _ ≪≫ S.toCellSystem.kernelToHomologyZeroIso m

open scoped Classical in
/-- The isomorphism `kernelToHomologyZeroIso` is the restriction to the kernel of the isomorphism
`H_m(M; i^* 𝓕) ≅ H_m(Ω²M)` of the cell system, read in singular homology. -/
@[reassoc]
theorem kernelToHomologyZeroIso_hom_ι :
    (S.kernelToHomologyZeroIso m).hom ≫
        (reducedSingularHomologyι (ModuleCat.of k k) m).app
          (TopCat.of (Ω (Ω M x₀) (Path.refl x₀))) =
      kernel.ι _ ≫ (S.toCellSystem.stageZeroHomologyIso m).hom ≫
        (singularCubicalHomologyIso k (TopCat.of (Ω (Ω M x₀) (Path.refl x₀))) m).inv := by
  rw [kernelToHomologyZeroIso, Iso.trans_hom, Category.assoc]
  -- Singular homology is the homology of the singular chains by definition only, so the two steps
  -- are pasted as terms.
  exact (whisker_eq _ (S.toCellSystem.kernelToHomologyZeroIso_hom_ι m)).trans
    (S.kernelToHomologyIsoCellSystem_hom_ι_assoc 0 m _ _)

open scoped Classical in
/-- **The kernel of `i_*` in degree zero is free on the nontrivial elements of `π₂(M, x₀)`**: it is
the reduced homology `H~₀(Ω²M; k)`, the kernel of the augmentation `k[π₂(M, x₀)] → k`, with the
basis `[γ] - [1]` (`kernelToHomologyZeroDegreeZeroLinearEquiv_symm_single`). -/
def kernelToHomologyZeroDegreeZeroLinearEquiv :
    ↑(kernel ((S.toHomology 0 0).app
      (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)))) ≃ₗ[k]
        ({a : π_ 2 M x₀ // a ≠ 1} →₀ k) :=
  (S.kernelToHomologyIsoCellSystem 0 0 _).toLinearEquiv.trans
    S.toCellSystem.kernelToHomologyZeroDegreeZeroLinearEquiv

open scoped Classical in
/-- The class of the kernel of `i_*` in degree zero given by the value `a` at the class of a
nontrivial double loop `γ` is, read in `H₀(Ω²M; k)` through `kernelToHomologyZeroIso`, the image of
`a` under the difference `[γ] - [1]` of the classes of the points `γ` and `1`. -/
theorem kernelToHomologyZeroDegreeZeroLinearEquiv_symm_single
    (γ : Ω (Ω M x₀) (Path.refl x₀)) (h : zerothHomotopyDoubleLoopSpaceEquiv x₀ (.mk γ) ≠ 1)
    (a : k) :
    (reducedSingularHomologyι (ModuleCat.of k k) 0).app (TopCat.of (Ω (Ω M x₀) (Path.refl x₀)))
        ((S.kernelToHomologyZeroIso 0).hom
          (S.kernelToHomologyZeroDegreeZeroLinearEquiv.symm (Finsupp.single ⟨_, h⟩ a))) =
      (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of (Ω (Ω M x₀) (Path.refl x₀))) γ -
        singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of (Ω (Ω M x₀) (Path.refl x₀)))
          (Path.refl (Path.refl x₀))).hom a := by
  rw [← S.toCellSystem.kernelToHomologyZeroDegreeZeroLinearEquiv_symm_single γ h a]
  -- Both sides start from the same class of the kernel for the cell system, on the left carried to
  -- the kernel for `S` and back.
  exact congrArg _ (congrArg _ (Iso.inv_hom_id_apply (S.kernelToHomologyIsoCellSystem 0 0 _) _))

open scoped Classical in
/-- **The constant loops kill a nonzero class** of DG Morse homology, over `ℤ/2`: if `π₂(M, x₀)` is
nontrivial or squaring is not onto some `π_{ℓ+3}(M, x₀)`, then the kernel of
`i_* : H_m(M; i^* 𝓕) → H_m(𝓛₀M; 𝓕)` is nonzero in some degree. Here `H_*(𝓛₀M; 𝓕)` is the direct
limit of the DG Morse homologies of the finite approximations of the free loop space. -/
theorem exists_ne_zero_toHomology_zero_app_eq_zero_zmod_two
    (S : FreeLoopDGMorseSystem hr (ZMod 2) (.const x₀))
    (hM : Nontrivial (π_ 2 M x₀) ∨
      ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) M x₀ ↦ a ^ 2) :
    ∃ m : ℕ, ∃ z, (S.toHomology 0 m).app (fibrationLocalSystem (ZMod 2)
      (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)) z = 0 ∧ z ≠ 0 := by
  simpa only [toHomology_app_apply_eq_zero_iff] using
    S.toCellSystem.exists_ne_zero_toHomology_zero_app_eq_zero_zmod_two hM

end FreeLoopDGMorseSystem

end TauCeti.Manifold
