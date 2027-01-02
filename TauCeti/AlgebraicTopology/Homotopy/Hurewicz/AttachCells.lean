/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.Topology.CWComplex.Abstract.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Hurewicz
public import TauCeti.AlgebraicTopology.Singular.Triple
import TauCeti.AlgebraicTopology.Cellular.AttachCells

/-!
# Relative Hurewicz classes of attached cells, and cancelling cells

Let `R` be an object of an abelian category in which coproducts indexed by the cells are exact. Let
`Y` be a Hausdorff space obtained from `X` by attaching `(n + 1)`-cells. The characteristic maps of
the cells, read as relative cubes of `(Y, X)`, have relative Hurewicz classes which form a basis of
`Hₙ₊₁(Y, X; R)` (`HomotopicalAlgebra.AttachCells.isIso_sigmaDesc_hurewicz`). The cubes may be based
at different points.

Now let the Hausdorff space `Z` be obtained from `X` by attaching `(n + 2)`-cells, giving `Y`, and
then `(n + 3)`-cells. Suppose that the cells of the two dimensions have the same index type, and
that the attaching sphere of each `(n + 3)`-cell agrees in `π_{n+2}(Y, X)` with the corresponding
`(n + 2)`-cell up to an element of the commutator subgroup, which is trivial for `n > 0`. The
relative Hurewicz map kills commutators, so the connecting morphism
`Hₙ₊₃(Z, Y; R) ⟶ Hₙ₊₂(Y, X; R)` sends each `(n + 3)`-cell to its `(n + 2)`-cell. So it is an
isomorphism
(`HomotopicalAlgebra.AttachCells.isIso_singularHomologyδ_of_ofHomotopyGroup_mul_eq`), and the
homology of `(Z, X)` vanishes
(`HomotopicalAlgebra.AttachCells.isZero_singularHomology_totalPair_of_isIso_singularHomologyδ`).
For `n = 0` this is how the plus construction preserves homology. The condition on the attaching
spheres passes to coverings (`IsCoveringMap.exists_lift_ofHomotopyGroup_mul_eq`), and so the cells
cancel there too.

## Main results

* `HomotopicalAlgebra.AttachCells.isIso_sigmaDesc_hurewicz`: the relative Hurewicz classes of the
  cells form a basis of the relative homology.
* `TauCeti.singularHomologyMap_comp_singularHomologyδ_eq_hurewicz`: the connecting morphism sends an
  `(n + 3)`-cell to the `(n + 2)`-cell which it cancels.
* `HomotopicalAlgebra.AttachCells.isIso_singularHomologyδ_of_ofHomotopyGroup_mul_eq`: for
  cancelling cells, the connecting morphism of the triple is an isomorphism.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, Proposition 4.40.
-/

public section

noncomputable section

open CategoryTheory Limits Topology AlgebraicTopology HomotopicalAlgebra
open scoped Topology.Homotopy

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X Y Z : TopCat.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- **Attached cells form a basis of the relative homology**, in terms of relative Hurewicz classes.
Let `Y` be a Hausdorff space obtained from `X` by attaching `(n + 1)`-cells, and let the relative
cubes `ρ i` of `(Y, X)`, based at any points `b i` of `X`, be the cells when read on the disk. If
coproducts indexed by the cells are exact in the coefficient category, then their Hurewicz classes
induce an isomorphism `∐ᵢ R ≅ Hₙ₊₁(Y, X; R)`. -/
theorem _root_.HomotopicalAlgebra.AttachCells.isIso_sigmaDesc_hurewicz [T2Space Y] {n : ℕ}
    (c : AttachCells.{w} (TopCat.RelativeCWComplex.basicCell (n + 1)) f) (hf : IsEmbedding f)
    {κ : Type w} (e : κ ≃ c.ι) [HasExactColimitsOfShape (Discrete κ) A] {b : κ → X}
    (ρ : ∀ k, RelGenLoop (Fin n) (⟨TopPair.of f hf, b k⟩ : BasedTopPair))
    (hρ : ∀ k, TopPair.Hom.fst (diskBoundaryPairToCube (n + 1) ≫
      RelGenLoop.toCubeBoundaryPairHom (ρ k)) = c.cell (e k)) :
    IsIso (Sigma.desc (f := fun _ ↦ R) (P := (TopPair.of f hf).singularHomology R (n + 1)) fun k ↦
      RelGenLoop.hurewicz (X := ⟨TopPair.of f hf, b k⟩) R (ρ k)) := by
  have := c.isIso_sigmaDesc_singularHomologyMap hf R e
    (fun k ↦ diskBoundaryPairToCube (n + 1) ≫ RelGenLoop.toCubeBoundaryPairHom (ρ k)) hρ
  have h : (Sigma.desc (f := fun _ ↦ R) (P := (TopPair.of f hf).singularHomology R (n + 1)) fun k ↦
      RelGenLoop.hurewicz (X := ⟨TopPair.of f hf, b k⟩) R (ρ k)) =
      Limits.Sigma.map (fun _ ↦ (singularHomologyDiskBoundaryPairIso R (n + 1)).inv) ≫
        Sigma.desc fun k ↦ TopPair.singularHomologyMap
          (diskBoundaryPairToCube (n + 1) ≫ RelGenLoop.toCubeBoundaryPairHom (ρ k)) R (n + 1) := by
    ext k
    simp [RelGenLoop.hurewicz_eq_singularHomologyDiskBoundaryPairIso_inv_comp]
  rw [h]
  infer_instance

/-! ### Cells that cancel the cells of one dimension lower -/

variable (T : TopTriple.{w}) {x : T.thd}
  {n : ℕ} {ω : Ω^ (Fin (n + 2)) T.snd (T.innerMap x)}
  {ρ : RelGenLoop (Fin (n + 1)) ⟨TopTriple.innerPair.obj T, x⟩}
  {χ : diskBoundaryPair.{w} (n + 3) ⟶ TopTriple.outerPair.obj T}

/-- **An `(n + 3)`-cell cancels an `(n + 2)`-cell.** Let `(Z, Y, X)` be a triple of spaces, and let
`χ` be a map from `(Dⁿ⁺³, Sⁿ⁺²)` to `(Z, Y)` that is given by a sphere `ω` on `Sⁿ⁺²`. If the classes
of `ω` and of a relative cube `ρ` in `π_{n+2}(Y, X, x)` agree up to an element of the commutator
subgroup, then the connecting morphism `Hₙ₊₃(Z, Y; R) ⟶ Hₙ₊₂(Y, X; R)` sends the class of `χ` to the
Hurewicz class of `ρ`. -/
@[reassoc]
theorem singularHomologyMap_comp_singularHomologyδ_eq_hurewicz
    (hχ : TopPair.Hom.snd χ = GenLoop.diskBoundaryMap ω)
    (h : ∃ c ∈ commutator (RelHomotopyGroup (Fin (n + 1)) ⟨TopTriple.innerPair.obj T, x⟩),
      RelHomotopyGroup.ofHomotopyGroup (X := ⟨TopTriple.innerPair.obj T, x⟩)
        (HomotopyGroup.congrEquiv (finSuccEquiv (n + 1)) ⟦ω⟧) * c = .mk ρ) :
    TopPair.singularHomologyMap χ R (n + 3) ≫ T.singularHomologyδ R (n + 3) (n + 2) rfl =
      (singularHomologyDiskBoundaryPairHurewiczIso.{w} (n + 1) R).hom ≫
        RelGenLoop.hurewicz R ρ := by
  let φ := SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd χ)) R (n + 2)
  -- By naturality of the connecting morphism, both sides are `δ ≫ φ ≫ π`.
  have hl : TopPair.singularHomologyMap χ R (n + 3) ≫
      (TopTriple.outerPair.obj T).singularHomologyδ R (n + 3) (n + 2) rfl =
        (diskBoundaryPair.{w} (n + 3)).singularHomologyδ R (n + 3) (n + 2) rfl ≫ φ :=
    (TopPair.singularHomologyδ_naturality R χ (n + 3) (n + 2) rfl).symm
  have hr : (singularHomologyDiskBoundaryPairHurewiczIso.{w} (n + 1) R).hom ≫
      GenLoop.hurewicz R ω =
        (diskBoundaryPair.{w} (n + 3)).singularHomologyδ R (n + 3) (n + 2) rfl ≫ φ := by
    simp only [φ, hχ]
    rw [GenLoop.hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp]
    exact singularHomologyDiskBoundaryPairHurewiczIso_hom_comp_hurewicz_assoc (n + 1) R _
  rw [TopTriple.singularHomologyδ_eq_comp_singularHomologyπ _ R (n + 3) (n + 2) rfl,
    ← hurewicz_comp_singularHomologyπ_eq_of_ofHomotopyGroup_mul_eq R h]
  -- The homology of the middle space of `T` is the target of `δ` and the source of `π` only up to
  -- unfolding, so the composite is reassociated as a term.
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (TopTriple.innerPair.obj T).singularHomologyπ R (n + 2))
      (hl.trans hr.symm)).trans (Category.assoc _ _ _)

/-- **Cells of adjacent dimensions cancel in homology.** Let `(Z, Y, X)` be a triple of spaces, with
`Z` Hausdorff, for which `Y` is obtained from `X` by attaching `(n + 2)`-cells and `Z` is obtained
from `Y` by attaching as many `(n + 3)`-cells. Read the `k`-th `(n + 2)`-cell as a relative cube
`ρ k` of `(Y, X)` at a point `b k` of `X`, and let the `k`-th `(n + 3)`-cell be attached along a
sphere `ω k` based at the same point. If the classes of `ω k` and `ρ k` in `π_{n+2}(Y, X, b k)`
agree up to an element of the commutator subgroup, and coproducts indexed by the cells are exact in
the coefficient category, then the connecting morphism `Hₙ₊₃(Z, Y; R) ⟶ Hₙ₊₂(Y, X; R)` is an
isomorphism. -/
theorem _root_.HomotopicalAlgebra.AttachCells.isIso_singularHomologyδ_of_ofHomotopyGroup_mul_eq
    {T : TopTriple.{w}} [T2Space T.fst]
    (c : AttachCells.{w} (TopCat.RelativeCWComplex.basicCell (n + 2)) T.innerMap)
    (c' : AttachCells.{w} (TopCat.RelativeCWComplex.basicCell (n + 3)) T.outerMap)
    {κ : Type w} (e : κ ≃ c.ι) (e' : κ ≃ c'.ι) [HasExactColimitsOfShape (Discrete κ) A]
    {b : κ → T.thd} (ρ : ∀ k, RelGenLoop (Fin (n + 1)) ⟨TopTriple.innerPair.obj T, b k⟩)
    (ω : ∀ k, Ω^ (Fin (n + 2)) T.snd (T.innerMap (b k)))
    (hρ : ∀ k, TopPair.Hom.fst (diskBoundaryPairToCube (n + 2) ≫
      RelGenLoop.toCubeBoundaryPairHom (ρ k)) = c.cell (e k))
    (hω : ∀ k, GenLoop.diskBoundaryMap (ω k) ≫ T.outerMap =
      TopCat.diskBoundaryInclusion (n + 3) ≫ c'.cell (e' k))
    (h : ∀ k, ∃ c ∈ commutator (RelHomotopyGroup (Fin (n + 1)) ⟨TopTriple.innerPair.obj T, b k⟩),
      RelHomotopyGroup.ofHomotopyGroup (X := ⟨TopTriple.innerPair.obj T, b k⟩)
        (HomotopyGroup.congrEquiv (finSuccEquiv (n + 1)) ⟦ω k⟧) * c = .mk (ρ k)) :
    IsIso (T.singularHomologyδ R (n + 3) (n + 2) rfl) := by
  have : T2Space T.snd := T.isEmbedding_outerMap.t2Space
  let χ (k : κ) : diskBoundaryPair.{w} (n + 3) ⟶ TopTriple.outerPair.obj T :=
    TopPair.ofHom (c'.cell (e' k)) (GenLoop.diskBoundaryMap (ω k)) (hω k)
  have h₃ : IsIso (Sigma.desc fun k ↦ TopPair.singularHomologyMap (χ k) R (n + 3)) :=
    -- The ambient map of `χ k` is the `k`-th `(n + 3)`-cell, by definition of `TopPair.ofHom`.
    c'.isIso_sigmaDesc_singularHomologyMap T.isEmbedding_outerMap R e' χ fun _ ↦ rfl
  let η (k : κ) : R ⟶ (TopTriple.innerPair.obj T).singularHomology R (n + 2) :=
    RelGenLoop.hurewicz (X := ⟨TopTriple.innerPair.obj T, b k⟩) R (ρ k)
  have h₂ : IsIso (Sigma.desc η) :=
    c.isIso_sigmaDesc_hurewicz R T.isEmbedding_innerMap e ρ hρ
  have hχ (k : κ) : TopPair.singularHomologyMap (χ k) R (n + 3) ≫
      T.singularHomologyδ R (n + 3) (n + 2) rfl =
        (singularHomologyDiskBoundaryPairHurewiczIso.{w} (n + 1) R).hom ≫ η k :=
    singularHomologyMap_comp_singularHomologyδ_eq_hurewicz R T rfl (h k)
  have hfac : (Sigma.desc fun k ↦ TopPair.singularHomologyMap (χ k) R (n + 3)) ≫
      T.singularHomologyδ R (n + 3) (n + 2) rfl =
        Limits.Sigma.map (fun _ ↦ (singularHomologyDiskBoundaryPairHurewiczIso.{w} (n + 1) R).hom) ≫
          Sigma.desc η := by
    refine Sigma.hom_ext _ _ fun k ↦ (Sigma.ι_comp_desc_assoc _ _ _).trans ((hχ k).trans ?_)
    simp
  have : IsIso ((Sigma.desc fun k ↦ TopPair.singularHomologyMap (χ k) R (n + 3)) ≫
      T.singularHomologyδ R (n + 3) (n + 2) rfl) := by
    rw [hfac]
    exact IsIso.comp_isIso' inferInstance h₂
  exact IsIso.of_isIso_comp_left
    (Sigma.desc fun k ↦ TopPair.singularHomologyMap (χ k) R (n + 3))
    (T.singularHomologyδ R (n + 3) (n + 2) rfl)

end TauCeti
