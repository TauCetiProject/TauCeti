/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Hurewicz
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.Topology.CWComplex.Abstract.ClosedEmbedding
import TauCeti.AlgebraicTopology.Cellular.AttachCells
import TauCeti.AlgebraicTopology.Homotopy.Relative.SerreFibration
import TauCeti.Topology.Homotopy.GenLoop.Covering

/-!
# Relative Hurewicz classes of attached cells, and cancelling cells

Let `Y` be a Hausdorff space obtained from `X` by attaching `(n + 1)`-cells. The characteristic maps
of the cells, read as relative cubes of `(Y, X)`, have relative Hurewicz classes which form a basis
of `Hₙ₊₁(Y, X; R)` (`HomotopicalAlgebra.AttachCells.isIso_sigmaDesc_hurewicz`). The cubes may be
based at different points.

Now let `Z` be obtained from `X` by attaching 2-cells, giving `Y`, and then 3-cells. Suppose that
the 2-cells and the 3-cells have the same index type, and that the attaching sphere of each 3-cell
agrees in `π₂(Y, X)` with the corresponding 2-cell up to an element of the commutator subgroup. The
relative Hurewicz map kills commutators, so the connecting morphism `H₃(Z, Y; R) ⟶ H₂(Y, X; R)`
sends each 3-cell to its 2-cell. So it is an isomorphism
(`TauCeti.isIso_singularHomologyδ_of_cancelling_cells`), and the homology of `(Z, X)` vanishes
(`TauCeti.isZero_singularHomology_totalPair_of_isIso_singularHomologyδ`). This is how the plus
construction preserves homology. The condition on the attaching spheres passes to coverings
(`TauCeti.exists_lift_ofHomotopyGroup_mul_eq`), and so the 3-cells cancel the 2-cells there too.

## Main results

* `HomotopicalAlgebra.AttachCells.isIso_sigmaDesc_hurewicz`: the relative Hurewicz classes of the
  cells form a basis of the relative homology.
* `TauCeti.exists_lift_ofHomotopyGroup_mul_eq`: the cancellation condition lifts to coverings.
* `TauCeti.singularHomologyMap_comp_singularHomologyδ_eq_hurewicz`: the connecting morphism sends a
  3-cell to the 2-cell which it cancels.
* `TauCeti.isIso_singularHomologyδ_of_cancelling_cells`,
  `TauCeti.isZero_singularHomology_totalPair_of_isIso_singularHomologyδ`: cancelling cells do not
  change the homology.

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
cubes `ρ i` of `(Y, X)`, based at any points `b i` of `X`, be the cells when read on the disk. Then
their Hurewicz classes induce an isomorphism `∐ᵢ R ≅ Hₙ₊₁(Y, X; R)`. -/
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

/-! ### A 3-cell cancelling a 2-cell -/

/-- Let `ω` be a sphere in the ambient space of a based pair `(Y, X, x)` whose class in
`π₂(Y, X, x)` agrees with that of a relative cube `ρ` up to an element of the commutator subgroup.
Then `ω` and `ρ` have the same class in `H₂(Y, X; R)`. -/
lemma hurewicz_comp_singularHomologyπ_eq_of_ofHomotopyGroup_mul_eq {P : BasedTopPair.{w}}
    {ω : Ω^ (Fin 2) P.pair.fst (P.pair.map P.basepoint)} {ρ : RelGenLoop (Fin 1) P}
    (h : ∃ c ∈ commutator (RelHomotopyGroup (Fin 1) P),
      RelHomotopyGroup.ofHomotopyGroup (HomotopyGroup.congrEquiv (finSuccEquiv 1) ⟦ω⟧) * c =
        .mk ρ) :
    GenLoop.hurewicz R ω ≫ P.pair.singularHomologyπ R 2 = RelGenLoop.hurewicz R ρ := by
  obtain ⟨c, hc, h⟩ := h
  have h' := congrArg (RelHomotopyGroup.hurewicz R 1) h
  rw [RelHomotopyGroup.hurewicz_mul, RelHomotopyGroup.hurewicz_eq_zero_of_mem_commutator R 0 hc,
    add_zero, RelHomotopyGroup.hurewicz_mk, RelHomotopyGroup.hurewicz_ofHomotopyGroup] at h'
  -- The degree `2` is `0 + 1 + 1` only up to unfolding, so the Hurewicz class of `ω` is identified
  -- by a term.
  exact Eq.trans (congrArg (· ≫ P.pair.singularHomologyπ R 2) <|
    (HomotopyGroup.hurewicz_mk R 1 _).symm.trans (congrArg (HomotopyGroup.hurewicz R 1)
      ((HomotopyGroup.congrEquiv (finSuccEquiv 1)).symm_apply_apply ⟦ω⟧)).symm) h'

/-- **The condition on the attaching spheres lifts to coverings.** Let `φ : P ⟶ Q` be a morphism of
based pairs whose ambient map is a covering and for which the subspace of `P` contains every point
over the subspace of `Q`. If the classes of `ω` and `ρ` in `π₂(Q)` agree up to an element of the
commutator subgroup, then `ω` and `ρ` have lifts to `P` with the same property. -/
theorem exists_lift_ofHomotopyGroup_mul_eq {P Q : BasedTopPair.{w}} (φ : P ⟶ Q)
    (hp : IsCoveringMap (TopPair.Hom.fst φ.toTopPairHom))
    (hφ : ∀ y, TopPair.Hom.fst φ.toTopPairHom y ∈ Set.range Q.pair.map →
      y ∈ Set.range P.pair.map)
    {ω : Ω^ (Fin 2) Q.pair.fst (Q.pair.map Q.basepoint)} {ρ : RelGenLoop (Fin 1) Q}
    (h : ∃ c ∈ commutator (RelHomotopyGroup (Fin 1) Q),
      RelHomotopyGroup.ofHomotopyGroup (HomotopyGroup.congrEquiv (finSuccEquiv 1) ⟦ω⟧) * c =
        .mk ρ) :
    ∃ (ω' : Ω^ (Fin 2) P.pair.fst (P.pair.map P.basepoint)) (ρ' : RelGenLoop (Fin 1) P),
      GenLoop.map (TopPair.Hom.fst φ.toTopPairHom).hom φ.fst_map_basepoint ω' = ω ∧
      RelGenLoop.map φ ρ' = ρ ∧
      ∃ c ∈ commutator (RelHomotopyGroup (Fin 1) P),
        RelHomotopyGroup.ofHomotopyGroup (HomotopyGroup.congrEquiv (finSuccEquiv 1) ⟦ω'⟧) * c =
          .mk ρ' := by
  have hlift {y} (hy : TopPair.Hom.fst φ.toTopPairHom (P.pair.map P.basepoint) = y)
      (ω : Ω^ (Fin 2) Q.pair.fst y) :
      ∃ ω', GenLoop.map (TopPair.Hom.fst φ.toTopPairHom).hom hy ω' = ω := by
    subst hy
    exact ⟨(hp.genLoopHomeomorph _).symm ω, GenLoop.ext _ _ fun y ↦
      (GenLoop.map_apply _ _ _ y).trans (hp.apply_genLoopHomeomorph_symm_apply _ ω y)⟩
  obtain ⟨ω', rfl⟩ := hlift φ.fst_map_basepoint ω
  obtain ⟨ρ', rfl⟩ :=
    RelGenLoop.map_surjective_of_mem_serreFibrations (hp.mem_serreFibrations) hφ ρ
  refine ⟨ω', ρ', rfl, rfl, ?_⟩
  obtain ⟨c, hc, h⟩ := h
  have hbij := RelHomotopyGroup.map_bijective_of_mem_serreFibrations (N := Fin 1)
    hp.mem_serreFibrations hφ
  have hsurj : Function.Surjective (RelHomotopyGroup.mapHom (N := Fin 1) φ) := fun a ↦
    (hbij.surjective a).imp fun b hb ↦ (RelHomotopyGroup.mapHom_apply φ b).trans hb
  rw [← map_commutator_of_surjective hsurj] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  refine ⟨c, hc, hbij.injective ?_⟩
  have hω : HomotopyGroup.map (TopPair.Hom.fst φ.toTopPairHom).hom φ.fst_map_basepoint
      (HomotopyGroup.congrEquiv (finSuccEquiv 1) ⟦ω'⟧) =
        HomotopyGroup.congrEquiv (finSuccEquiv 1) ⟦GenLoop.map _ φ.fst_map_basepoint ω'⟧ :=
    (HomotopyGroup.map_congrEquiv ..).trans (congrArg _ (HomotopyGroup.map_mk ..))
  rw [RelHomotopyGroup.map_mul, RelHomotopyGroup.map_ofHomotopyGroup, hω, RelHomotopyGroup.map_mk,
    ← h, RelHomotopyGroup.mapHom_apply]

variable (T : TopTriple.{w}) {x : T.thd}
  {ω : Ω^ (Fin 2) T.snd (T.innerMap x)} {ρ : RelGenLoop (Fin 1) ⟨TopTriple.innerPair.obj T, x⟩}
  {χ : diskBoundaryPair.{w} 3 ⟶ TopTriple.outerPair.obj T}

/-- **A 3-cell cancels a 2-cell.** Let `(Z, Y, X)` be a triple of spaces, and let `χ` be a map from
`(D³, S²)` to `(Z, Y)` that is given by a sphere `ω` on `S²`. If the classes of `ω` and of a
relative cube `ρ` in `π₂(Y, X, x)` agree up to an element of the commutator subgroup, then the
connecting morphism `H₃(Z, Y; R) ⟶ H₂(Y, X; R)` sends the class of `χ` to the Hurewicz class of
`ρ`. -/
@[reassoc]
theorem singularHomologyMap_comp_singularHomologyδ_eq_hurewicz
    (hχ : TopPair.Hom.snd χ = GenLoop.diskBoundaryMap ω)
    (h : ∃ c ∈ commutator (RelHomotopyGroup (Fin 1) ⟨TopTriple.innerPair.obj T, x⟩),
      RelHomotopyGroup.ofHomotopyGroup (X := ⟨TopTriple.innerPair.obj T, x⟩)
        (HomotopyGroup.congrEquiv (finSuccEquiv 1) ⟦ω⟧) * c = .mk ρ) :
    TopPair.singularHomologyMap χ R 3 ≫ T.singularHomologyδ R 3 2 rfl =
      (singularHomologyDiskBoundaryPairHurewiczIso.{w} 1 R).hom ≫ RelGenLoop.hurewicz R ρ := by
  let φ := SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd χ)) R 2
  -- By naturality of the connecting morphism, both sides are `δ ≫ φ ≫ π`.
  have hl : TopPair.singularHomologyMap χ R 3 ≫
      (TopTriple.outerPair.obj T).singularHomologyδ R 3 2 rfl =
        (diskBoundaryPair.{w} 3).singularHomologyδ R 3 2 rfl ≫ φ :=
    (TopPair.singularHomologyδ_naturality R χ 3 2 rfl).symm
  have hr : (singularHomologyDiskBoundaryPairHurewiczIso.{w} 1 R).hom ≫ GenLoop.hurewicz R ω =
      (diskBoundaryPair.{w} 3).singularHomologyδ R 3 2 rfl ≫ φ := by
    simp only [φ, hχ]
    rw [GenLoop.hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp]
    exact singularHomologyDiskBoundaryPairHurewiczIso_hom_comp_hurewicz_assoc 1 R _
  rw [TopTriple.singularHomologyδ_eq_comp_singularHomologyπ _ R 3 2 rfl,
    ← hurewicz_comp_singularHomologyπ_eq_of_ofHomotopyGroup_mul_eq R h]
  -- The homology of the middle space of `T` is the target of `δ` and the source of `π` only up to
  -- unfolding, so the composite is reassociated as a term.
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (TopTriple.innerPair.obj T).singularHomologyπ R 2) (hl.trans hr.symm)).trans
      (Category.assoc _ _ _)

section Cells

variable {T} [T2Space T.fst]
  (c₂ : AttachCells.{w} (TopCat.RelativeCWComplex.basicCell 2) T.innerMap)
  (c₃ : AttachCells.{w} (TopCat.RelativeCWComplex.basicCell 3) T.outerMap)
  {κ : Type w} (e₂ : κ ≃ c₂.ι) (e₃ : κ ≃ c₃.ι) {b : κ → T.thd}
  (ρ : ∀ k, RelGenLoop (Fin 1) ⟨TopTriple.innerPair.obj T, b k⟩)
  (ω : ∀ k, Ω^ (Fin 2) T.snd (T.innerMap (b k)))

include c₂ c₃ e₂ e₃

/-- **The 3-cells cancel the 2-cells.** Let `(Z, Y, X)` be a triple of spaces, with `Z` Hausdorff,
for which `Y` is obtained from `X` by attaching 2-cells and `Z` is obtained from `Y` by attaching
as many 3-cells. Read the `k`-th 2-cell as a relative cube `ρ k` of `(Y, X)` at a point
`b k` of `X`, and let the `k`-th 3-cell be attached along a sphere `ω k` based at the same point. If
the classes of `ω k` and `ρ k` in `π₂(Y, X, b k)` agree up to an element of the commutator subgroup,
then the connecting morphism `H₃(Z, Y; R) ⟶ H₂(Y, X; R)` is an isomorphism. -/
theorem isIso_singularHomologyδ_of_cancelling_cells [HasExactColimitsOfShape (Discrete κ) A]
    (hρ : ∀ k, TopPair.Hom.fst (diskBoundaryPairToCube 2 ≫
      RelGenLoop.toCubeBoundaryPairHom (ρ k)) = c₂.cell (e₂ k))
    (hω : ∀ k, GenLoop.diskBoundaryMap (ω k) ≫ T.outerMap =
      TopCat.diskBoundaryInclusion 3 ≫ c₃.cell (e₃ k))
    (h : ∀ k, ∃ c ∈ commutator (RelHomotopyGroup (Fin 1) ⟨TopTriple.innerPair.obj T, b k⟩),
      RelHomotopyGroup.ofHomotopyGroup (X := ⟨TopTriple.innerPair.obj T, b k⟩)
        (HomotopyGroup.congrEquiv (finSuccEquiv 1) ⟦ω k⟧) * c = .mk (ρ k)) :
    IsIso (T.singularHomologyδ R 3 2 rfl) := by
  have : T2Space T.snd := T.isEmbedding_outerMap.t2Space
  let χ (k : κ) : diskBoundaryPair.{w} 3 ⟶ TopTriple.outerPair.obj T :=
    TopPair.ofHom (c₃.cell (e₃ k)) (GenLoop.diskBoundaryMap (ω k)) (hω k)
  have h₃ : IsIso (Sigma.desc fun k ↦ TopPair.singularHomologyMap (χ k) R 3) :=
    -- The ambient map of `χ k` is the `k`-th 3-cell, by definition of `TopPair.ofHom`.
    c₃.isIso_sigmaDesc_singularHomologyMap T.isEmbedding_outerMap R e₃ χ fun _ ↦ rfl
  let η (k : κ) : R ⟶ (TopTriple.innerPair.obj T).singularHomology R 2 :=
    RelGenLoop.hurewicz (X := ⟨TopTriple.innerPair.obj T, b k⟩) R (ρ k)
  have h₂ : IsIso (Sigma.desc η) :=
    c₂.isIso_sigmaDesc_hurewicz R T.isEmbedding_innerMap e₂ ρ hρ
  have hχ (k : κ) : TopPair.singularHomologyMap (χ k) R 3 ≫ T.singularHomologyδ R 3 2 rfl =
      (singularHomologyDiskBoundaryPairHurewiczIso.{w} 1 R).hom ≫ η k :=
    singularHomologyMap_comp_singularHomologyδ_eq_hurewicz R T rfl (h k)
  have hfac : (Sigma.desc fun k ↦ TopPair.singularHomologyMap (χ k) R 3) ≫
      T.singularHomologyδ R 3 2 rfl =
        Limits.Sigma.map (fun _ ↦ (singularHomologyDiskBoundaryPairHurewiczIso.{w} 1 R).hom) ≫
          Sigma.desc η := by
    refine Sigma.hom_ext _ _ fun k ↦ (Sigma.ι_comp_desc_assoc _ _ _).trans ((hχ k).trans ?_)
    simp
  have : IsIso ((Sigma.desc fun k ↦ TopPair.singularHomologyMap (χ k) R 3) ≫
      T.singularHomologyδ R 3 2 rfl) := by
    rw [hfac]
    exact IsIso.comp_isIso' inferInstance h₂
  exact IsIso.of_isIso_comp_left
    (Sigma.desc fun k ↦ TopPair.singularHomologyMap (χ k) R 3) (T.singularHomologyδ R 3 2 rfl)

omit e₂ e₃ in
/-- If `Y` is obtained from `X` by attaching 2-cells and the Hausdorff space `Z` from `Y` by
attaching 3-cells, then the homology of `(Z, X)` vanishes as soon as the connecting morphism
`H₃(Z, Y; R) ⟶ H₂(Y, X; R)` is an isomorphism. -/
theorem isZero_singularHomology_totalPair_of_isIso_singularHomologyδ
    [HasExactColimitsOfShape (Discrete c₂.ι) A] [HasExactColimitsOfShape (Discrete c₃.ι) A]
    (hδ : IsIso (T.singularHomologyδ R 3 2 rfl)) (n : ℕ) :
    IsZero ((TopTriple.totalPair.obj T).singularHomology R n) := by
  have : T2Space T.snd := T.isEmbedding_outerMap.t2Space
  have h₂ {k : ℕ} (hk : k ≠ 2) : IsZero ((TopTriple.innerPair.obj T).singularHomology R k) :=
    c₂.isZero_singularHomology_topPairOf_of_ne T.isEmbedding_innerMap R (Equiv.refl _) hk
  have h₃ {k : ℕ} (hk : k ≠ 3) : IsZero ((TopTriple.outerPair.obj T).singularHomology R k) :=
    c₃.isZero_singularHomology_topPairOf_of_ne T.isEmbedding_outerMap R (Equiv.refl _) hk
  refine (T.singularHomology_exact_total R n).isZero_X₂ ?_ ?_
  · obtain rfl | hn := eq_or_ne n 2
    · exact (cancel_epi (T.singularHomologyδ R 3 2 rfl)).1
        ((T.singularHomologyδ_comp R 3 2 rfl).trans comp_zero.symm)
    · exact (h₂ hn).eq_of_src _ _
  · obtain rfl | hn := eq_or_ne n 3
    · exact (cancel_mono (T.singularHomologyδ R 3 2 rfl)).1
        ((T.comp_singularHomologyδ R 3 2 rfl).trans zero_comp.symm)
    · exact (h₃ hn).eq_of_tgt _ _

end Cells

end TauCeti
