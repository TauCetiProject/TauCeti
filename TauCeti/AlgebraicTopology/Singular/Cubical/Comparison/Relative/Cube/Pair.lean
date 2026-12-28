/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Relative
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.IntervalGenerator

/-!
# The fundamental cycles of the cube pair and of the boundary of the cube

The identity cube `upCube (m + 1)` of `Iᵐ⁺¹` sends the boundary of the cube into `∂Iᵐ⁺¹`, so it is
a relative cycle of the normalized cubical chains of the cube pair `(Iᵐ⁺¹, ∂Iᵐ⁺¹)`
(`TauCeti.cubeBoundaryPairCycle`). A singular cube `c` of a pair `P` sending the boundary of the
cube into the subspace is a map of pairs `c : (Iᵐ⁺¹, ∂Iᵐ⁺¹) ⟶ P` (`TauCeti.cubeBoundaryPairHom`),
and it sends the class of this fundamental cycle to the class of `c` in relative cubical homology
(`TauCeti.homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle`). For a generalized loop
`p : Ω^ (Fin (m + 1)) X x`, read in relative singular homology through the cubical–simplicial
comparison, this says that `p_*[Iᵐ⁺¹]` is the image of the cubical Hurewicz class of `p` in
`Hₘ₊₁(X, {x})` (`GenLoop.singularHomologyMap_toCubeBoundaryPairHom_cubeBoundaryPairCycle`).

In dimension one, over every ring `k`, the class of the fundamental cycle, read in relative
singular homology, is minus the generator `TauCeti.singularHomologyCubeBoundaryPairIso` of
`H₁(I¹, ∂I¹; k) ≅ k`
(`TauCeti.singularCubicalHomologyIso_inv_homologyπ_cubeBoundaryPairCycle_zero`). In every dimension
it is the generator up to a sign, determined in
`TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Generator`, and
`TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Free` deduces that the
relative cubical homology is free on the class of the fundamental cycle.

The boundary of the identity cube, the signed sum of the faces of `Iᵐ⁺¹`, is a cycle of `∂Iᵐ⁺¹`
(`TauCeti.cubeBoundaryCycle`), and the connecting morphism of the pair sends `[Iᵐ⁺¹]` to its class
(`TauCeti.cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle`).

## Main declarations

* `TauCeti.mapsTo_upCube_boundary`: the identity cube sends the boundary of the cube into the
  subspace of the cube pair.
* `TauCeti.cubeBoundaryPairHom_fst_comp_upCube`: a cube is the image of the identity cube under the
  map of pairs it defines.
* `TauCeti.cubeBoundaryPairCycle`: the fundamental relative cycle of the cube pair.
* `TauCeti.homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle`: `c_*[Iᵐ⁺¹] = [c]` in relative
  cubical homology.
* `GenLoop.singularHomologyMap_toCubeBoundaryPairHom_cubeBoundaryPairCycle`: a generalized loop
  `p` carries `[Iᵐ⁺¹]`, read in relative singular homology, to its cubical Hurewicz class.
* `TauCeti.cubeBoundaryCycle`: the fundamental cycle of `∂Iᵐ⁺¹`, the boundary of the identity cube.
* `TauCeti.cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle`: `δ[Iᵐ⁺¹] = [∂Iᵐ⁺¹]`.
* `TauCeti.injective_cubicalHomologyδ_cubeBoundaryPair`: the connecting morphism
  `Hₘ₊₁(Iᵐ⁺¹, ∂Iᵐ⁺¹) ⟶ Hₘ(∂Iᵐ⁺¹)` is injective.
* `TauCeti.singularCubicalHomologyIso_inv_homologyπ_cubeBoundaryPairCycle_zero`: in dimension one,
  `[I¹]` is minus the singular generator of `H₁(I¹, ∂I¹; k)` over every ring `k`.
* `TauCeti.isZero_cubicalHomology_cubeBoundaryPair_of_ne`: `Hⱼ(Iⁿ, ∂Iⁿ; k) = 0` for `j ≠ n`.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, the Hurewicz map defined by a generator of `Hₙ(Dⁿ, ∂Dⁿ)`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set
open scoped unitInterval Topology.Homotopy

universe u

namespace TauCeti

variable (k : Type u) [Ring k]

/-- The identity cube `upCube m` sends the boundary of `Iᵐ` into the subspace `∂Iᵐ` of the cube
pair. -/
lemma mapsTo_upCube_boundary (m : ℕ) :
    MapsTo (upCube.{u} m : SingularCube (cubeBoundaryPair.{u} m).fst m) (Cube.boundary (Fin m))
      (range (cubeBoundaryPair.{u} m).map) :=
  fun y hy ↦ ⟨⟨ULift.up y, hy⟩, rfl⟩

/-- A cube `c` of the ambient space of a pair is the image of the identity cube `upCube m` under the
map of pairs `TauCeti.cubeBoundaryPairHom c hc` that it defines. -/
lemma cubeBoundaryPairHom_fst_comp_upCube {P : TopPair.{u}} {m : ℕ} (c : SingularCube P.fst m)
    (hc : MapsTo c (Cube.boundary (Fin m)) (range P.map)) :
    (TopPair.Hom.fst (cubeBoundaryPairHom c hc)).hom.comp
      (upCube.{u} m : SingularCube (cubeBoundaryPair.{u} m).fst m) = c :=
  ContinuousMap.ext fun _ ↦ cubeBoundaryPairHom_fst_apply c hc _

/-- The fundamental relative cycle of the cube pair `(Iᵐ⁺¹, ∂Iᵐ⁺¹)`: the identity cube `upCube`,
as a relative cycle of the normalized cubical chains with coefficients in `k`. -/
def cubeBoundaryPairCycle (m : ℕ) :
    ((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).cycles (m + 1) :=
  TopPair.cubicalCycleOfCube k _ (mapsTo_upCube_boundary (m + 1))

/-- The underlying relative chain of the fundamental cycle of the cube pair is the identity cube. -/
@[simp]
theorem iCycles_cubeBoundaryPairCycle (m : ℕ) :
    ((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).iCycles (m + 1)
        (cubeBoundaryPairCycle k m) =
      TopPair.cubicalChainOfCube k
        (upCube.{u} (m + 1) : SingularCube (cubeBoundaryPair.{u} (m + 1)).fst (m + 1)) :=
  TopPair.iCycles_cubicalCycleOfCube ..

/-- The identity cube represents the class of the fundamental cycle of the cube pair. -/
theorem isCubicalRepresentative_ofCube_upCube (m : ℕ) :
    (cubeBoundaryPair.{u} (m + 1)).IsCubicalRepresentative k
      (NormalizedCubicalChain.ofCube _ k (upCube.{u} (m + 1)))
      (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
        (cubeBoundaryPairCycle k m)) :=
  (TopPair.isCubicalRepresentative_iff _ _).2 ⟨_, by
    rw [iCycles_cubeBoundaryPairCycle]; exact TopPair.cokernel_π_f_ofCube k _, rfl⟩

/-- The map of pairs `c : (Iᵐ⁺¹, ∂Iᵐ⁺¹) ⟶ P` given by a cube `c` sends the class of the fundamental
cycle of the cube pair to the class of `c` in relative cubical homology. -/
theorem homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle {P : TopPair.{u}} {m : ℕ}
    (c : SingularCube P.fst (m + 1)) (hc : MapsTo c (Cube.boundary (Fin (m + 1))) (range P.map)) :
    HomologicalComplex.homologyMap
        (TopPair.cubicalChainComplexMap k (cubeBoundaryPairHom c hc)) (m + 1)
        (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
          (cubeBoundaryPairCycle k m)) =
      (P.cubicalChainComplex k).homologyπ (m + 1) (TopPair.cubicalCycleOfCube k c hc) := by
  -- The cube `c ∘ upCube` is `c`.
  have hcid := cubeBoundaryPairHom_fst_comp_upCube c hc
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  exact congrArg _ ((TopPair.cyclesMap_cubicalCycleOfCube k _ _ _ (by rw [hcid]; exact hc)).trans
    (by simp only [hcid]))

/-- **A generalized loop carries the fundamental cycle to its cubical Hurewicz class**: over every
ring `k`, the map of pairs `p : (Iᵐ⁺¹, ∂Iᵐ⁺¹) ⟶ (X, {x})` of a generalized loop carries the class of
the fundamental cycle, read in relative singular homology, to the cubical Hurewicz class of `p`,
read in singular homology and then in the relative homology of `(X, {x})`. -/
theorem _root_.GenLoop.singularHomologyMap_toCubeBoundaryPairHom_cubeBoundaryPairCycle
    {X : Type u} [TopologicalSpace X] {x : X} {m : ℕ} (p : Ω^ (Fin (m + 1)) X x) :
    TopPair.singularHomologyMap (GenLoop.toCubeBoundaryPairHom p) (ModuleCat.of k k) (m + 1)
        ((TopPair.singularCubicalHomologyIso k (cubeBoundaryPair.{u} (m + 1)) (m + 1)).inv
          (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
            (cubeBoundaryPairCycle k m))) =
      (TopPair.ofSubset ({x} : Set (TopCat.of X))).singularHomologyπ (ModuleCat.of k k) (m + 1)
        ((singularCubicalHomologyIso k (TopCat.of X) (m + 1)).inv
          (GenLoop.cubicalHurewicz k p)) := by
  let Q := TopPair.ofSubset ({x} : Set (TopCat.of X))
  have ha := ConcreteCategory.congr_hom (TopPair.singularCubicalHomologyIso_inv_naturality k
    (GenLoop.toCubeBoundaryPairHom p) (m + 1))
      (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
        (cubeBoundaryPairCycle k m))
  -- In relative cubical homology, `p` carries the fundamental cycle to its own class, which is the
  -- image of its cubical Hurewicz class.
  have hb : HomologicalComplex.homologyMap
      (TopPair.cubicalChainComplexMap k (GenLoop.toCubeBoundaryPairHom p)) (m + 1)
        (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
          (cubeBoundaryPairCycle k m)) =
      HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map Q.map))
        (m + 1) (GenLoop.cubicalHurewicz k p) := by
    rw [GenLoop.toCubeBoundaryPairHom_eq_cubeBoundaryPairHom]
    exact (homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle k _ _).trans
      (GenLoop.homologyMap_π_cubicalHurewicz k p).symm
  have hd := ConcreteCategory.congr_hom
    (TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv k Q (m + 1))
      (GenLoop.cubicalHurewicz k p)
  simp only [ConcreteCategory.comp_apply] at ha hd
  -- Chain the naturality square of the comparison, `hb` and the compatibility square `hd`; the
  -- ambient spaces of the pairs agree only up to unfolding, so `hd` closes the goal by `exact`.
  rw [← ha, hb]
  exact hd

/-! ### The boundary of the fundamental cycle -/

/-- The **fundamental cycle of the boundary of the cube** `∂Iᵐ⁺¹`: the boundary of the identity
cube, the signed sum `∑ᵢ (-1)ⁱ (∂ᵢ¹ - ∂ᵢ⁰)` of the faces of `Iᵐ⁺¹`, as a normalized cubical
`m`-cycle of `∂Iᵐ⁺¹` with coefficients in `k`. -/
def cubeBoundaryCycle (m : ℕ) :
    ((normalizedCubicalChainComplex k).obj (cubeBoundaryPair.{u} (m + 1)).snd).cycles m :=
  TopPair.cubicalBoundaryCycleOfCube k _ (mapsTo_upCube_boundary (m + 1))

/-- The underlying chain of the fundamental cycle of `∂Iᵐ⁺¹` is the boundary of the identity
cube, read in `∂Iᵐ⁺¹`. -/
theorem iCycles_cubeBoundaryCycle (m : ℕ) :
    (((normalizedCubicalChainComplex k).obj (cubeBoundaryPair.{u} (m + 1)).snd).iCycles m).hom
        (cubeBoundaryCycle k m) =
      TopPair.cubicalBoundaryChainOfCube k _ (mapsTo_upCube_boundary.{u} (m + 1)) :=
  TopPair.iCycles_cubicalBoundaryCycleOfCube ..

/-- The connecting morphism `Hₘ₊₁(Iᵐ⁺¹, ∂Iᵐ⁺¹) ⟶ Hₘ(∂Iᵐ⁺¹)` sends the class of the fundamental
cycle of the cube pair to the class of the fundamental cycle of the boundary. -/
theorem cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle (m : ℕ) :
    ((cubeBoundaryPair.{u} (m + 1)).cubicalHomologyδ k (m + 1) m).hom
        (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
          (cubeBoundaryPairCycle k m)) =
      ((normalizedCubicalChainComplex k).obj (cubeBoundaryPair.{u} (m + 1)).snd).homologyπ m
        (cubeBoundaryCycle k m) :=
  TopPair.cubicalHomologyδ_homologyπ_cubicalCycleOfCube k _ _

/-- The normalized cubical homology of the cube `Iᵐ⁺¹` vanishes in positive degrees, since the
cube is contractible. -/
private lemma isZero_homology_cubeBoundaryPair_fst (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    IsZero (((normalizedCubicalChainComplex k).obj (cubeBoundaryPair.{u} (m + 1)).fst).homology
      n) :=
  (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k) _ hn).of_iso
    (singularCubicalHomologyIso k _ n).symm

/-- The connecting morphism `Hₘ₊₁(Iᵐ⁺¹, ∂Iᵐ⁺¹) ⟶ Hₘ(∂Iᵐ⁺¹)` of relative cubical homology is
injective, since the cube is contractible. -/
theorem injective_cubicalHomologyδ_cubeBoundaryPair (m : ℕ) :
    Function.Injective ((cubeBoundaryPair.{u} (m + 1)).cubicalHomologyδ k (m + 1) m).hom :=
  (ModuleCat.mono_iff_injective _).1
    (((cubeBoundaryPair.{u} (m + 1)).cubicalHomology_exact_relative k (m + 1) m).mono_g
      ((isZero_homology_cubeBoundaryPair_fst k m (Nat.succ_ne_zero m)).eq_of_src _ _))

/-! ### Dimension one -/

/-- In dimension one, the face `SingularCube.face 0 t` of the identity cube of `I¹`, for
`t ∈ {0, 1}` and read in `∂I¹`, is the point cube at the endpoint `TauCeti.cubeEnd t ht`. -/
private lemma liftSnd_face_upCube_zero {t : I} (ht : t = 0 ∨ t = 1)
    (h : ∀ x, SingularCube.face 0 t
      (upCube.{u} 1 : SingularCube (cubeBoundaryPair.{u} 1).fst 1) x ∈
        range (cubeBoundaryPair.{u} 1).map) :
    (cubeBoundaryPair.{u} 1).liftSnd _ h = SingularCube.point (cubeEnd.{u} t ht) := by
  refine ContinuousMap.ext fun x ↦ (TopPair.liftSnd_apply_eq_iff _ _ x _).2 ?_
  rw [SingularCube.point_apply, map_cubeEnd]
  -- The face is spelled on `(cubeBoundaryPair 1).fst` rather than `cubeModel 1`, so
  -- `SingularCube.face_apply` is applied by unification rather than by rewriting.
  refine (SingularCube.face_apply 0 t (upCube 1) x).trans (ULift.ext (funext fun i ↦ ?_))
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  simp [cubePoint_down, upCube]

/-- **In dimension one the fundamental cycle of the cube pair is minus the singular generator**,
over every ring `k`: the class of `TauCeti.cubeBoundaryPairCycle k 0` in `H₁(I¹, ∂I¹; k)`, read in
relative singular homology, is minus the generator `TauCeti.singularHomologyCubeBoundaryPairIso` of
`H₁(I¹, ∂I¹; k) ≅ k`. Its boundary is `[1] - [0]` in `H₀(∂I¹; k)`, that of the generator is
`[0] - [1]`. -/
theorem singularCubicalHomologyIso_inv_homologyπ_cubeBoundaryPairCycle_zero :
    (TopPair.singularCubicalHomologyIso k (cubeBoundaryPair.{u} 1) 1).inv
        (((cubeBoundaryPair.{u} 1).cubicalChainComplex k).homologyπ 1 (cubeBoundaryPairCycle k 0)) =
      -(singularHomologyCubeBoundaryPairIso (ModuleCat.of k k) 1).inv (1 : k) := by
  let P := cubeBoundaryPair.{u} 1
  apply (ConcreteCategory.bijective_of_isIso (TopPair.singularCubicalHomologyIso k P 1).hom).1
  rw [Iso.inv_hom_id_apply]
  apply injective_cubicalHomologyδ_cubeBoundaryPair k 0
  have key : (TopPair.singularCubicalHomologyIso k P 1).hom ≫ P.cubicalHomologyδ k 1 0 =
      P.singularHomologyδ (ModuleCat.of k k) 1 0 ≫ (singularCubicalHomologyIso k P.snd 0).hom :=
    TopPair.singularCubicalHomologyIso_hom_cubicalHomologyδ k P 1 0
  -- The singular connecting morphism sends the generator to `[0] - [1]`.
  have hδ : (singularCubicalHomologyIso k P.snd 0).hom
      ((P.singularHomologyδ (ModuleCat.of k k) 1 0).hom
        ((singularHomologyCubeBoundaryPairIso (ModuleCat.of k k) 1).inv (1 : k))) =
        (singularCubicalHomologyIso k P.snd 0).hom
            ((singularHomology₀Section (ModuleCat.of k k) (cubeEnd.{u} 0 (Or.inl rfl))).hom 1) -
          (singularCubicalHomologyIso k P.snd 0).hom
            ((singularHomology₀Section (ModuleCat.of k k) (cubeEnd.{u} 1 (Or.inr rfl))).hom 1) :=
    (congrArg (singularCubicalHomologyIso k P.snd 0).hom.hom (ConcreteCategory.congr_hom
      (singularHomologyCubeBoundaryPairIso_one_inv_singularHomologyδ.{u} (ModuleCat.of k k))
        (1 : k))).trans (map_sub _ _ _)
  rw [cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle, ← ModuleCat.comp_apply, key]
  rw [map_neg]
  refine Eq.trans ?_ (congrArg Neg.neg hδ).symm
  rw [neg_sub]
  rw [singularCubicalHomologyIso_hom_singularHomology₀Section,
    singularCubicalHomologyIso_hom_singularHomology₀Section, ← map_sub]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [iCycles_cubeBoundaryCycle, map_sub, iCycles_cubicalCycleOfPoint, iCycles_cubicalCycleOfPoint]
  refine (TopPair.cubicalBoundaryChainOfCube_def (m := 0) k _
    (mapsTo_upCube_boundary.{u} (0 + 1))).trans ?_
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero,
    pow_zero, one_smul]
  -- The faces are spelled on `cubeBoundaryPair (0 + 1)`, so the endpoint lemma is applied by
  -- unification rather than by rewriting.
  exact congrArg₂ (· - ·)
    (congrArg (NormalizedCubicalChain.ofCube _ k) (liftSnd_face_upCube_zero (Or.inr rfl) _))
    (congrArg (NormalizedCubicalChain.ofCube _ k) (liftSnd_face_upCube_zero (Or.inl rfl) _))

/-! ### Vanishing outside the dimension of the cube -/

/-- **The relative cubical homology of the cube pair vanishes outside its dimension**:
`Hⱼ(Iⁿ, ∂Iⁿ; k) = 0` for `j ≠ n`, over every ring `k`. -/
theorem isZero_cubicalHomology_cubeBoundaryPair_of_ne {n j : ℕ} (hj : j ≠ n) :
    IsZero (((cubeBoundaryPair.{u} n).cubicalChainComplex k).homology j) :=
  (isZero_singularHomology_cubeBoundaryPair_of_ne (ModuleCat.of k k) n hj).of_iso
    (TopPair.singularCubicalHomologyIso k _ j).symm

end TauCeti
